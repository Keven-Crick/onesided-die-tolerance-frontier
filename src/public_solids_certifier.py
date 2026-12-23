#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Exact census and centre tolerance of public one-sided solids, all measured with one verifier.
Pure stdlib (int / fractions.Fraction / math.isqrt).  No floating point enters any decision."""
import hashlib, json, os, platform, sys, time
sys.set_int_max_str_digits(0)
sys.dont_write_bytecode = True

from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, isqrt


def _need(flag, why):
    if not flag:
        raise ValueError(why)


def _dot(x, y):
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def _cross(x, y):
    return (
        x[1] * y[2] - x[2] * y[1],
        x[2] * y[0] - x[0] * y[2],
        x[0] * y[1] - x[1] * y[0],
    )


def _diff(a, b):
    return tuple(a[i] * b[3] - b[i] * a[3] for i in range(3))


def _neg(a):
    return tuple(-x for x in a)


def _red(x):
    g = gcd(*x)
    return tuple(t // g for t in x)


def _hom(x):
    w = lcm(*(a.denominator for a in x))
    return tuple(int(a * w) for a in x) + (w,)


def _meet(a, b, c):
    d = _dot(_cross(a, b), c)
    _need(d != 0, "parallel")
    x, y, z = _cross(b, c), _cross(c, a), _cross(a, b)
    p = tuple(u * a[3] + v * b[3] + w * c[3] for u, v, w in zip(x, y, z)) + (d,)
    return _red(p if d > 0 else _neg(p))


def exact_hull(P):
    N = len(P)
    _need(N >= 4, "too few planes")
    _need(all(len(p) == 4 and p[3] > 0 and _dot(p, p) > 0 for p in P), "origin/normal")
    _need(len(P) == len(set(map(_red, P))), "duplicate plane")
    nxt = [{} for _ in P]
    ends = {}
    for i, j in combinations(range(N), 2):
        a, b = P[i], P[j]
        d = _cross(a, b)
        D = _dot(d, d)
        if not D:
            continue
        x = tuple(t * a[3] + s * b[3] for t, s in zip(_cross(b, d), _cross(d, a)))
        lo = hi = None
        ok = True
        for k, c in enumerate(P):
            if k == i or k == j:
                continue
            m = _dot(c, d)
            t = c[3] * D - _dot(c, x)
            if not m:
                if t < 0:
                    ok = False
                    break
                continue
            if m > 0:
                if hi is None or t * hi[1] < hi[0] * m:
                    hi = (t, m, k)
            elif lo is None or -t * lo[1] > lo[0] * (-m):
                lo = (-t, -m, k)
            if lo and hi and lo[0] * hi[1] > hi[0] * lo[1]:
                ok = False
                break
        if not ok:
            continue
        _need(lo is not None and hi is not None, "unbounded")
        _need(lo[0] * hi[1] < hi[0] * lo[1], "non-simple contact")
        u_v, v_v = (tuple(sorted((i, j, item[2]))) for item in (lo, hi))
        _need(u_v not in nxt[i] and v_v not in nxt[j], "branch")
        nxt[i][u_v] = v_v
        nxt[j][v_v] = u_v
        ends[(i, j)] = (u_v, v_v)
    T = sorted(set().union(*nxt))
    index = {x: idx for idx, x in enumerate(T)}
    V = [_meet(*(P[i] for i in tr)) for tr in T]
    for v, tr in zip(V, T):
        for i, a in enumerate(P):
            slack = a[3] * v[3] - _dot(v, a)
            _need(slack == 0 if i in tr else slack > 0, "non-strict support")
    F = []
    for i, row in enumerate(nxt):
        _need(len(row) >= 3, "redundant plane")
        p = min(row)
        f = []
        for _ in range(len(row)):
            _need(index[p] not in f, "cycle")
            f.append(index[p])
            p = row[p]
        _need(index[p] == f[0], "open face")
        for k, b in enumerate(f):
            a_v, c_v = V[f[k - 1]], V[f[(k + 1) % len(f)]]
            _need(_dot(_cross(_diff(V[b], a_v), _diff(c_v, V[b])), P[i]) > 0, "nonconvex turn")
        F.append(f)
    E = {(index[a], index[b]): ij for ij, (a, b) in ends.items()}
    _need(len(V) + len(F) == len(E) + 2 and 3 * len(V) == 2 * len(E), "Euler")
    return V, F, E, T


def exact_integrate(V, F):
    total = Q(0)
    mom = [Q(0), Q(0), Q(0)]
    for f in F:
        a = V[f[0]]
        for i, j in zip(f[1:], f[2:]):
            b, c = V[i], V[j]
            w = Q(_dot(a, _cross(b, c)), a[3] * b[3] * c[3])
            _need(w > 0, "orientation")
            total += w
            for k in range(3):
                mom[k] += w * (Q(a[k], a[3]) + Q(b[k], b[3]) + Q(c[k], c[3]))
    return total / 6, _hom([x / (4 * total) for x in mom])


def exact_integrate_barycenter(V, F, E):
    """Independent face-barycenter double-pyramid exact integration."""
    VQ = [[Q(x, w[3]) for x in w[:3]] for w in V]
    centers = [[sum(VQ[j][k] for j in f) / len(f) for k in range(3)] for f in F]
    terms = [[], [], [], []]
    for (a, b), (fi, fj) in E.items():
        for i in (fi, fj):
            x, y, z = centers[i], VQ[a], VQ[b]
            cr = (
                y[1] * z[2] - y[2] * z[1],
                y[2] * z[0] - y[0] * z[2],
                y[0] * z[1] - y[1] * z[0],
            )
            v = abs(x[0] * cr[0] + x[1] * cr[1] + x[2] * cr[2]) / 6
            _need(v > 0, "barycenter pyramid volume <= 0")
            terms[0].append(v)
            for k in range(3):
                terms[k + 1].append(v * (x[k] + y[k] + z[k]) / 4)

    def pairadd(lst):
        while len(lst) > 1:
            lst = [a + b for a, b in zip(lst[::2], lst[1::2])] + (lst[-1:] if len(lst) % 2 else [])
        return lst[0]

    vol, mx, my, mz = map(pairadd, terms)
    return vol, _hom([mx / vol, my / vol, mz / vol])


def _normal_form(n, p):
    return _red(tuple(t * p[3] for t in n) + (-_dot(n, p),))


def exact_survey_and_independent(P, V, F, E, G):
    """Run BOTH conormal/tangent-cone 10^-30 isqrt survey AND all-outside-vertex cross-check."""
    cells = {}
    rows = []
    ctr = [0, 0, 0]
    for i, p in enumerate(P):
        _need(_dot(p, G) < p[3] * G[3], "exterior center")
        cells["F" + str(i)] = []
    for a in range(len(V)):
        cells["V" + str(a)] = []
    for (a, b), (i, j) in E.items():
        name = f"E{a}-{b}"
        cells[name] = []
        for u_i, v_i, h in ((a, b, i), (b, a, j)):
            d = _diff(V[v_i], V[u_i])
            ep = _normal_form(d, V[u_i])
            co = _normal_form(_cross(P[h], d), V[u_i])
            cells[name].extend([("end" + str(u_i), ep), ("face" + str(h), co)])
            cells["V" + str(u_i)].append((name, ep))
            cells["F" + str(h)].append((name, co))

    scale = 10 ** 60
    center = tuple(x * scale // G[3] for x in G[:3])
    for name, C in cells.items():
        vals = []
        for src, n in C:
            s = _dot(n, center) + n[3] * scale
            den = _dot(n, n)
            _need(den > 0, "zero normal")
            e = abs(n[0]) + abs(n[1]) + abs(n[2])
            m = isqrt((max(abs(s) - e, 0) ** 2) // (10 ** 60 * den))
            if abs(s) <= e or isqrt(((abs(s) + e) ** 2) // (10 ** 60 * den)) != m:
                s = _dot(n, G) + n[3] * G[3]
                m = isqrt(s * s * 10 ** 60 // (G[3] ** 2 * den))
            _need(m > 0, "zero/unresolved slack at " + name + " " + src)
            vals.append((m if s > 0 else -m, src, n))
        small = min(vals)
        inside = small[0] > 0
        if inside:
            ctr["FEV".index(name[0])] += 1
        rows.append((name, inside, small, vals))
    _need(ctr[0] - ctr[1] + ctr[2] == 2, "index sum")

    # Independent all-other-planes & all-outside-vertices audit
    unit48 = 10 ** 48
    g48 = [x * unit48 // G[3] for x in G[:3]] + [unit48]

    def sign_vec(a, n):
        u_val = _dot(_diff(g48, a), n)
        if abs(u_val) <= a[3] * (abs(n[0]) + abs(n[1]) + abs(n[2])):
            u_val = _dot(_diff(G, a), n)
        return (u_val > 0) - (u_val < 0)

    ind_hits = [[], [], []]
    for i, a in enumerate(P):
        aa = _dot(a, a)
        scores = []
        for j, b in enumerate(P):
            if j == i:
                continue
            ab = _dot(a, b)
            n = (a[0] * ab - b[0] * aa, a[1] * ab - b[1] * aa, a[2] * ab - b[2] * aa)
            off = aa * b[3] - ab * a[3]
            s = _dot(n, G) + off * G[3]
            scores.append((s > 0) - (s < 0))
        _need(min(scores) != 0, "ind face zero")
        if min(scores) > 0:
            ind_hits[0].append(i)
    for i, a in enumerate(V):
        scores = [sign_vec(a, _diff(b, a)) for j, b in enumerate(V) if j != i]
        _need(min(scores) != 0, "ind vert zero")
        if min(scores) > 0:
            ind_hits[2].append(i)
    for (i, j) in E.keys():
        a, b = V[i], V[j]
        d = _diff(b, a)
        l2 = _dot(d, d)
        scores = [sign_vec(a, d), sign_vec(b, _diff(a, b))]
        for k, w in enumerate(V):
            if k in (i, j):
                continue
            r = _diff(w, a)
            h = _dot(d, r)
            scores.append(sign_vec(a, (r[0] * l2 - d[0] * h, r[1] * l2 - d[1] * h, r[2] * l2 - d[2] * h)))
        _need(min(scores) != 0, "ind edge zero")
        if min(scores) > 0:
            ind_hits[1].append((i, j))

    _need([len(ind_hits[0]), len(ind_hits[1]), len(ind_hits[2])] == ctr, "independent census mismatch")
    order = sorted((abs(m), name, src) for name, _, (m, src, _), _ in rows)
    ep = min((abs(m), name, src) for name, _, _, vals in rows if name.startswith("E") for m, src, _ in vals if src.startswith("end"))
    bound30 = min(order[0][0], ep[0])
    accepted = [name for name, inside, _, _ in rows if inside]
    return ctr, bound30, order[0], ep, accepted, ind_hits


def exact_certify_planes(P):
    """Full clean-room exact rational certification of integer half-space list P."""
    V, F, E, T = exact_hull(P)
    vol1, G1 = exact_integrate(V, F)
    vol2, G2 = exact_integrate_barycenter(V, F, E)
    _need(vol1 == vol2 and G1 == G2, "dual integration mismatch")
    ctr, bound30, worst_dec, worst_ep, accepted, ind_hits = exact_survey_and_independent(P, V, F, E, G1)
    vol_f = float(vol1)
    scale_1L = 100.0 / (vol_f ** (1.0 / 3.0))  # mm per unit at 1L (1e6 mm^3)
    min_edge_sq = min(
        Q(_dot(_diff(V[b], V[a]), _diff(V[b], V[a])), (V[a][3] * V[b][3]) ** 2)
        for (a, b) in E.keys()
    )
    min_edge_mm = (float(min_edge_sq) ** 0.5) * scale_1L
    norm_r = (bound30 / 1e30) / (vol_f ** (1.0 / 3.0))
    um_1L = norm_r * 1e5
    return dict(
        F=len(P), E=len(E), V=len(V),
        counts=ctr, accepted=accepted,
        volume_float=vol_f,
        G_float=[x / G1[3] for x in G1[:3]],
        lower30=str(bound30),
        norm_radius=norm_r,
        um_1L=um_1L,
        min_edge_mm_1L=min_edge_mm,
        worst_decision=[worst_dec[0] / 1e30, worst_dec[1], worst_dec[2]],
        worst_endpoint=[worst_ep[0] / 1e30, worst_ep[1], worst_ep[2]],
    )


def rationalize_u(u, den=10 ** 12):
    """Convert float dual vectors u (u.x <= 1) to primitive integer halfspaces (ax, ay, az, b)."""
    P = []
    for row in u:
        ax = int(round(float(row[0]) * den))
        ay = int(round(float(row[1]) * den))
        az = int(round(float(row[2]) * den))
        P.append(_red((ax, ay, az, int(den))))
    return P


SOLIDS_SHA256 = "5ea4a8c261d1982599ef7ec3d3d1be05d6f4859b6324d6686be78a4756297c9b"


def arg(name, default=None):
    for a in sys.argv[1:]:
        if a.startswith(name + "="):
            return a[len(name) + 1:]
    return default


def sha_planes(P):
    return hashlib.sha256(("\n".join(" ".join(map(str, r)) for r in P) + "\n").encode()).hexdigest()


def solid(P):
    V, F, E, T = exact_hull(P)
    vol, G = exact_integrate(V, F)
    vol2, G2 = exact_integrate_barycenter(V, F, E)
    _need(vol == vol2 and G == G2, "two exact integrations disagree")
    return V, F, E, T, vol, G


def census_at(P, V, F, E, G):
    ctr, bound30, dec, ep, acc, ind = exact_survey_and_independent(P, V, F, E, G)
    return ctr, bound30, dec, ep, acc


def radius(b30, vol):
    """largest n with n / 10^20 * volume^(1/3) <= the certified bound b30 / 10^30"""
    lo, hi, v = 0, 10 ** 20, b30 ** 3 * vol.denominator
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m ** 3 * vol.numerator * 10 ** 30 <= v:
            lo = m
        else:
            hi = m
    return lo


def main():
    t0 = time.time()
    isa = platform.machine()
    _need(arg("isa_expect") in (None, isa), "isa mismatch " + isa)
    raw = open(arg("solids"), "rb").read()
    _need(hashlib.sha256(raw).hexdigest() == SOLIDS_SHA256, "input hash")
    core = {}
    cube = [tuple(s * int(i == j) for i in range(3)) + (1,) for j in range(3) for s in (-1, 1)]
    _need(exact_certify_planes(cube)["counts"] == [6, 12, 8], "cube")
    for name, rows in sorted(json.loads(raw).items()):
        P = [tuple(r) for r in rows]
        try:
            V, F, E, T, vol, G = solid(P)
            ctr, b30, dec, ep, acc = census_at(P, V, F, E, G)
            n = radius(b30, vol)
            core[name] = dict(F=len(P), E=len(E), V=len(V), census=ctr, um_1L_floor=str(Q(n, 10 ** 15)), um_1L="%d.%06d" % (n // 10 ** 15, n // 10 ** 9 % 10 ** 6), planes_sha256=sha_planes(P))
        except ValueError as e:
            core[name] = dict(F=len(P), rejected=str(e))
        print(name, json.dumps({k: v for k, v in core[name].items() if k not in ("um_1L_floor", "planes_sha256")}), flush=True)
    ref = core["dr_jo_112_zenodo_25149617"]
    _need(ref["census"] == [1, 0, 1] and abs(Q(ref["um_1L_floor"]) - Q(3500482, 10 ** 6)) < Q(1, 10 ** 6), "published reference")
    out = dict(verdict="PASS", complete=True, isa=isa, python=platform.python_version(), priority="see the paper for related work", core=core, canonical_digest=hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest(), wall_s=round(time.time() - t0, 2))
    with open(arg("out", "result.json"), "w") as f:
        json.dump(out, f)
    print("PASS", out["canonical_digest"][:16], out["wall_s"])


if __name__ == "__main__":
    main()
