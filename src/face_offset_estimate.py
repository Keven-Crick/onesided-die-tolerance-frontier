#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""First-order estimate of how far all face planes may be off at once, and an exact test of the worst pattern.

NOT a certificate. Face k moves outward by delta_k (its direction does not change). Then every edge keeps its
direction, the corner u = planes i, j, k moves by the inverse of the 3x3 matrix of unit normals, and the centroid
moves by (A_k / V) (c_k - G) per unit of delta_k, where A_k and c_k are area and centroid of the face. Each
equilibrium condition is a signed distance m, so sum_k |dm / d delta_k| is its largest loss per unit of offset.
A condition that has to hold survives offsets up to |m| / sum; a cell without equilibrium stays one as long as
any single violated condition stays violated. The estimate is the smallest value over all cells.

The sign pattern that attains it is then applied with exact rational offsets of 0.95 and 1.05 times the
estimate, and the exact census is computed. It has to survive the first. Where it also survives the second
(other violated conditions still protect the limiting cell), 1.25 times the estimate is tested as well.

    python3 -B src/face_offset_estimate.py out=data/results/face_offset_estimate.json
"""
import json
import math
import pathlib
import sys
from fractions import Fraction as Q

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import frontier_certifier as fc  # noqa: E402


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def estimate(P):
    """(estimate in units of the plane table, sign per face, limiting cell, exact volume)"""
    V, F, E, T, vol, G = fc.solid(P)
    Gq = [Q(x, G[3]) for x in G[:3]]
    X = [[float(Q(w[k], w[3]) - Gq[k]) for k in range(3)] for w in V]  # corners relative to the centroid
    N = []
    for p in P:
        r = math.sqrt(sum(float(x) ** 2 for x in p[:3]))
        N.append([x / r for x in p[:3]])
    volume = float(vol)
    dG = []
    for n, f in zip(N, F):
        area, cen = 0.0, [0.0] * 3
        for i, j in zip(f[1:], f[2:]):
            a, b, c = X[f[0]], X[i], X[j]
            w = dot(n, cross([b[k] - a[k] for k in range(3)], [c[k] - a[k] for k in range(3)])) / 2
            area += w
            cen = [cen[k] + w * (a[k] + b[k] + c[k]) / 3 for k in range(3)]
        dG.append([x / volume for x in cen])  # (A / V) (c - G), with G at the origin
    dU = []  # corner -> {face: derivative of its position}
    for tr in T:
        a, b, c = (N[i] for i in tr)
        det = dot(a, cross(b, c))
        dU.append({tr[0]: [x / det for x in cross(b, c)], tr[1]: [x / det for x in cross(c, a)], tr[2]: [x / det for x in cross(a, b)]})

    cells = {}
    for (a, b), (i, j) in E.items():
        for u, v, h in ((a, b, i), (b, a, j)):
            d = [X[v][k] - X[u][k] for k in range(3)]
            for kind, vec in (("end", d), ("face", cross(N[h], d))):
                r = math.sqrt(dot(vec, vec))
                t = [x / r for x in vec]
                m = -dot(t, X[u])
                g = [dot(t, dG[k]) - (dot(t, dU[u][k]) if k in dU[u] else 0.0) for k in range(len(P))]
                row = (m, abs(m) / sum(map(abs, g)), g)
                cells.setdefault("E%d-%d" % (a, b), []).append(row)
                cells.setdefault(("V%d" % u) if kind == "end" else ("F%d" % h), []).append(row)
    limits, census = [], [0, 0, 0]
    for name, rows in cells.items():
        if all(m > 0 for m, _, _ in rows):
            census["FEV".index(name[0])] += 1
            limits.append(min(((e, name, m, g) for m, e, g in rows), key=lambda t: t[0]))
        else:
            limits.append(max(((e, name, m, g) for m, e, g in rows if m < 0), key=lambda t: t[0]))
    if census != [1, 0, 1]:
        raise ValueError("float census %s" % census)
    e, name, m, g = min(limits, key=lambda t: t[0])
    signs = [(-1 if m > 0 else 1) * (1 if x > 0 else -1) for x in g]
    return e, signs, name, vol


def moved(P, signs, eps):
    """offset of every face by the rational length eps (up to the rounding of |normal| to 1e-15)"""
    R = []
    for p, s in zip(P, signs):
        r = Q(math.isqrt(fc._dot(p, p) * 10 ** 30), 10 ** 15)
        d = Q(p[3]) + s * eps * r
        R.append(fc._red((p[0] * d.denominator, p[1] * d.denominator, p[2] * d.denominator, d.numerator)))
    return R


def main():
    out = pathlib.Path(next((a[4:] for a in sys.argv[1:] if a.startswith("out=")), ROOT / "data/results/face_offset_estimate.json"))
    solids = json.loads((ROOT / "data/inputs/frontier_solids.json").read_text())["own"]
    solids = {"solid_" + k.split("_")[1]: v for k, v in solids.items()}
    solids["solid_111"] = [list(map(int, line.split())) for line in (ROOT / "data/inputs/solid_111.planes.txt").read_text().splitlines()]
    res = {}
    for name in sorted(solids):
        P = [tuple(p) for p in solids[name]]
        e, signs, cell, vol = estimate(P)
        um = e * 1e5 / float(vol) ** (1 / 3)
        test = {}
        for label, f in (("0.95", Q(95, 100)), ("1.05", Q(105, 100)), ("1.25", Q(125, 100))):
            if label == "1.25" and test["1.05"] != [1, 0, 1]:
                break
            try:
                test[label] = fc.measure(moved(P, signs, Q(e) * f))[1]["census"]
            except ValueError as err:
                test[label] = "not evaluated: " + str(err)
        res[name] = {"faces": len(P), "all_faces_offset_um_at_one_litre": float("%.5g" % um), "limiting_cell": cell, "exact_census_at_worst_pattern": test}
        print(name, json.dumps(res[name]), flush=True)
    doc = {"status": "first-order floating-point estimate, not certified; parallel offsets of the faces only, no tilts",
           "exact_test": "exact census after applying the estimated worst sign pattern at 0.95 and 1.05 (if needed 1.25) times the estimate; one pattern per solid, not a proof for all patterns",
           "solids": res}
    out.write_text(json.dumps(doc, indent=1) + "\n")


if __name__ == "__main__":
    main()
