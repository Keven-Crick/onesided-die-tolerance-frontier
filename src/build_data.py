#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Write data/solids/ (plane tables, meshes) and data/results/empirical_fit.json from the exact integer planes.

Hull, volume, centroid and census are computed over integers and fractions by frontier_certifier.py. Coordinates
are converted to millimetres at a volume of one litre and rounded once, to nine decimals; the ASCII and the binary
mesh and the viewer all use these rounded coordinates.

    python3 -B src/build_data.py
"""
import hashlib
import json
import math
import pathlib
import struct
import sys
from fractions import Fraction as Q

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import frontier_certifier as fc  # noqa: E402

DIGITS = 9


def cube_root(q, digits=40):
    """floor of q^(1/3) at the given number of decimals, as a fraction"""
    n = q.numerator * 10 ** (3 * digits) // q.denominator
    lo, hi = 0, 1 << (n.bit_length() // 3 + 2)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m ** 3 <= n:
            lo = m
        else:
            hi = m
    return Q(lo, 10 ** digits)


def decimals(q, digits=DIGITS):
    """nearest decimal string of a fraction"""
    n = round(q * 10 ** digits)
    s = "%0*d" % (digits + 1, abs(n))
    return ("-" if n < 0 else "") + s[:-digits] + "." + s[-digits:]


def fan_start(loop, X):
    """rotate a face loop so that a fan from its first corner has the largest possible smallest triangle"""
    def worst(r):
        a = X[r[0]]
        out = []
        for i, j in zip(r[1:], r[2:]):
            u, v = ([X[k][c] - a[c] for c in range(3)] for k in (i, j))
            out.append(math.sqrt((u[1] * v[2] - u[2] * v[1]) ** 2 + (u[2] * v[0] - u[0] * v[2]) ** 2 + (u[0] * v[1] - u[1] * v[0]) ** 2))
        return min(out)
    return max((loop[k:] + loop[:k] for k in range(len(loop))), key=worst)


def geometry(P):
    """corners in mm at one litre as decimal strings, face loops, corner triples, centroid, scale, volume, hull"""
    V, F, E, T, vol, G = fc.solid(P)
    s = 100 / cube_root(vol)
    X = [[decimals(Q(w[k], w[3]) * s) for k in range(3)] for w in V]
    Xf = [[float(x) for x in w] for w in X]
    return X, [fan_start(f, Xf) for f in F], T, [Q(G[k], G[3]) * s for k in range(3)], s, vol, (V, F, E, G)


def triangles(P, X, loops):
    """(unit normal, three corners) in floating point, face by face"""
    for p, f in zip(P, loops):
        a, b, c = (float(x) for x in p[:3])
        r = math.sqrt(a * a + b * b + c * c)
        for i, j in zip(f[1:], f[2:]):
            yield (a / r, b / r, c / r), [[float(x) for x in X[k]] for k in (f[0], i, j)]


def ascii_stl(name, P, X, loops):
    out = ["solid " + name]
    for n, tri in triangles(P, X, loops):
        out.append("facet normal %.9f %.9f %.9f" % n)
        out.append(" outer loop")
        out += ["  vertex %.9f %.9f %.9f" % tuple(v) for v in tri]
        out += [" endloop", "endfacet"]
    return "\n".join(out + ["endsolid " + name]) + "\n"


def binary_stl(name, P, X, loops):
    tris = list(triangles(P, X, loops))
    head = (name + " | one-sided solid, 1 litre, millimetres | Keven Crick 2026, Apache-2.0").encode().ljust(80)
    return b"".join([head, struct.pack("<I", len(tris))] + [struct.pack("<12fH", *n, *tri[0], *tri[1], *tri[2], 0) for n, tri in tris])


def fit(points):
    """least squares for A (1 - F0 / F); returns A, F0"""
    n = len(points)
    mx, mt = sum(1 / f for f, _ in points) / n, sum(t for _, t in points) / n
    b = sum((1 / f - mx) * (t - mt) for f, t in points) / sum((1 / f - mx) ** 2 for f, _ in points)
    a = mt - b * mx
    return a, -b / a


def fit_document(core, notes):
    now = [(v["F"], float(Q(v["um_1L_floor"]))) for v in core["own"].values()]
    early = [(int(k), v) for k, v in notes["first_generation_tolerances_um"].items()]
    law = lambda f, a=1984.0, f0=110.91: a * (1 - f0 / f)  # noqa: E731
    a, f0 = fit(early)
    b, g0 = fit([p for p in now if p[0] <= 118])
    dev = {str(f): round(100 * (law(f) / t - 1), 2) for f, t in now}
    return {"status": "empirical fit, not a theorem; no lower bound on the number of faces follows from it",
            "formula_um_at_one_litre": "1984 * (1 - 110.91 / F)",
            "fitted_to": "first-generation solids with 112 to 118 faces, before any solid with 120 or more faces existed",
            "refit_of_first_generation": {"amplitude_um": round(a, 2), "zero_at_faces": round(f0, 3)},
            "refit_of_released_112_to_118": {"amplitude_um": round(b, 2), "zero_at_faces": round(g0, 3)},
            "formula_over_certified_minus_1_percent": dev,
            "largest_deviation_120_to_200_percent": max(abs(v) for k, v in dev.items() if int(k) >= 120),
            "caution": "the search for larger solids took its first target margins from this formula, so the agreement is not a blind prediction"}


def derived(P, X, E, vol, s, tol_um):
    """lengths in mm at one litre, and how much material may be missing at 50 mm from the centre of mass"""
    Y = [[float(x) for x in w] for w in X]
    dist = lambda a, b: math.sqrt(sum((x - y) ** 2 for x, y in zip(Y[a], Y[b])))  # noqa: E731
    planes = min(float(p[3] * s) / math.sqrt(float(fc._dot(p, p))) for p in P)  # centroid and origin agree to 1e-9 mm
    r = tol_um / 1000
    return {"conditions": 4 * len(E), "shortest_edge_mm": round(min(dist(a, b) for a, b in E), 4),
            "greatest_width_mm": round(max(dist(a, b) for a in range(len(Y)) for b in range(a)), 1),
            "centroid_to_nearest_face_plane_mm": round(planes, 1),
            "largest_void_at_50_mm_cm3": round(1000 * r / (50 + r), 3)}


def main():
    load = lambda rel: json.loads((ROOT / rel).read_text(encoding="utf-8"))  # noqa: E731
    core = load("data/results/frontier_certificate.json")["core"]
    s111 = load("data/results/solid111_certificate.json")["core"]
    offsets = load("data/results/face_offset_estimate.json")["solids"]
    notes = load("data/results/search_notes.json")
    planes = {"solid_" + k.split("_")[1]: v for k, v in load("data/inputs/frontier_solids.json")["own"].items()}
    planes["solid_111"] = [list(map(int, line.split())) for line in (ROOT / "data/inputs/solid_111.planes.txt").read_text().splitlines()]
    out = ROOT / "data/solids"
    out.mkdir(parents=True, exist_ok=True)
    extra, public = {}, core["public"]
    for name, rows in sorted(planes.items()):
        P = [tuple(p) for p in rows]
        X, loops, T, cen, s, vol, (V, F, E, G) = geometry(P)
        ctr, b30, dec, ep, acc = fc.census_at(P, V, F, E, G)
        if ctr != [1, 0, 1]:
            raise SystemExit(name + ": census " + str(ctr))
        n = fc.radius(b30, vol)
        cert = s111["radius"] if name == "solid_111" else core["own"]["faces_" + name[6:]]
        if str(Q(n, 10 ** 15)) != cert["um_1L_floor"]:
            raise SystemExit(name + ": tolerance differs from the certificate")
        stable, top = int(acc[0][1:]), int(acc[1][1:])
        a, b = map(int, dec[1][1:].split("-"))
        text = "".join(" ".join(map(str, p)) + "\n" for p in P)
        doc = {"name": name, "faces": len(P), "edges": len(E), "corners": len(V),
               "census": {"stable_faces": ctr[0], "saddle_edges": ctr[1], "unstable_corners": ctr[2]},
               "certified_centre_tolerance_um_at_one_litre": fc.micrometres(n),
               "certified_centre_tolerance_exact_lower_bound_um": str(Q(n, 10 ** 15)),
               "estimated_all_faces_offset_um_at_one_litre": offsets[name]["all_faces_offset_um_at_one_litre"],
               "estimate_status": "first-order floating-point estimate, not certified",
               "stable_face": stable, "unstable_corner": top, "unstable_corner_on_faces": list(T[top]),
               "nearest_limit": {"face": int(dec[2][4:]), "edge": [a, b]},
               "centroid_mm_at_one_litre": [decimals(x) for x in cen],
               "mm_per_table_unit_at_one_litre": decimals(s, 20),
               "convention": "each plane [a, b, c, d] of integers means a x + b y + c z <= d; the origin is an interior point; faces are numbered from 0 in table order; corners are numbered by the sorted triples of their faces",
               "planes_sha256": hashlib.sha256(text.encode()).hexdigest(), "license": "Apache-2.0", "planes": rows}
        body = json.dumps({k: v for k, v in doc.items() if k != "planes"}, indent=1)
        table = ",\n".join("  " + json.dumps(p) for p in rows)
        (out / (name + ".json")).write_text(body[:-2] + ',\n "planes": [\n' + table + "\n ]\n}\n", encoding="utf-8")
        (out / (name + ".planes.txt")).write_text(text)
        (out / (name + ".ascii.stl")).write_text(ascii_stl(name, P, X, loops))
        (out / (name + ".binary.stl")).write_bytes(binary_stl(name, P, X, loops))
        if any(abs(x) > Q(1, 10 ** 9) for x in cen):
            raise SystemExit(name + ": origin is not the centroid")
        extra[name] = derived(P, X, E, vol, s, float(Q(n, 10 ** 15)))
        print(name, len(P), len(E), len(V), fc.micrometres(n), flush=True)
    (ROOT / "data/results/empirical_fit.json").write_text(json.dumps(fit_document(core, notes), indent=1) + "\n")
    tol = {k[6:]: float(Q(v["um_1L_floor"])) for k, v in core["own"].items()}
    best = {f: max(float(Q(v["um_1L_floor"])) for v in public.values() if v["F"] == f) for f in sorted({v["F"] for v in public.values()})}
    ref = [tuple(p) for p in load("data/inputs/frontier_solids.json")["public"]["dr_jo_112_zenodo_25149617"]]
    (V, F, E, G, order), _ = fc.measure(ref)
    row = order[0][2]
    step = -Q(fc._dot(row, G) + row[3] * G[3], G[3] * fc._dot(row, row)) * Q(1001, 1000)
    beyond = fc.census_at(ref, V, F, E, fc.shift(G, row, step))[0]
    doc = {"published_112_face_solid_census_at_1.001_of_the_limit": beyond, "solids": extra, "best_measured_public_tolerance_um_by_faces": {str(k): round(v, 6) for k, v in best.items()},
           "centre_tolerance_over_face_estimate": dict(zip(("smallest", "largest"), (round(f([tol[k] / offsets["solid_" + k]["all_faces_offset_um_at_one_litre"] for k in tol]), 1) for f in (min, max)))),
           "widths_mm_of_the_fourteen": dict(zip(("smallest", "largest"), (f(v["greatest_width_mm"] for k, v in extra.items() if k != "solid_111") for f in (min, max)))),
           "shortest_edge_mm_of_the_fourteen": min(v["shortest_edge_mm"] for k, v in extra.items() if k != "solid_111"),
           "smallest_centroid_to_face_plane_mm": min(v["centroid_to_nearest_face_plane_mm"] for v in extra.values()),
           "ratio_112_faces_to_best_public_112": round(tol["112"] / best[112], 2),
           "ratio_200_faces_to_best_public_112": round(tol["200"] / best[112], 1),
           "ratio_111_faces_to_public_111": round(float(Q(s111["radius"]["um_1L_floor"])) / best[111], 2)}
    (ROOT / "data/results/derived_values.json").write_text(json.dumps(doc, indent=1) + "\n")


if __name__ == "__main__":
    main()
