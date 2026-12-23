#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Write the generated tables and figures of the paper (paper/gen_*.tex) from data/.

    python3 -B src/make_tables.py
"""
import json
import math
import pathlib
import sys

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from build_data import geometry  # noqa: E402

SIZES = (112, 113, 114, 115, 116, 117, 118, 120, 125, 130, 140, 150, 175, 200)
PUBLIC = (("qadmium_111_pr_333779", "qadmium, \\#333779", "LTS333779"), ("dr_jo_112_zenodo_25149617", "Dr.Jo", "DrJo112"),
          ("mikkolaaks0_112_pr_286371", "mikkolaaks0, \\#286371", "LTS286371"), ("cornels_lab_112_pr_332227", "cornels-lab, \\#332227", "LTS332227"),
          ("mmwth_113_pr_258111", "mmwth, \\#258111", "LTS258111"), ("granaria_113_pr_247861", "granaria, \\#247861", "LTS247861"),
          ("dr_jo_114_zenodo_25061767", "Dr.Jo", "DrJo114"), ("futurum_dev_116_pr_224987", "futurum-dev, \\#224987", "LTS224987"),
          ("batmanvane_123_pr_221417", "batmanvane, \\#221417", "LTS221417"), ("futurum_dev_124_pr_222345", "futurum-dev, \\#222345", "LTS222345"))


def load(rel):
    return json.loads((ROOT / rel).read_text(encoding="utf-8"))


def cut(s, n=3):
    return s[:s.index(".") + 1 + n]


def tables():
    cert = load("data/results/frontier_certificate.json")["core"]
    est, der, fit = load("data/results/face_offset_estimate.json")["solids"], load("data/results/derived_values.json")["solids"], load("data/results/empirical_fit.json")
    out, rows = {}, []
    for f in SIZES:
        c, name = cert["own"]["faces_%d" % f], "solid_%d" % f
        rows.append("%d & %d & %d & %s & %s & $%+.2f$ & %.2f & %s \\\\" % (f, c["E"], c["V"], format(der[name]["conditions"], ",").replace(",", "\\,"), c["um_1L"], fit["formula_over_certified_minus_1_percent"][str(f)], est[name]["all_faces_offset_um_at_one_litre"], "$(%d,%d,%d)$" % tuple(c["nearest_change"]["census"])))
    out["gen_frontier.tex"] = "\n".join(rows)
    rows = []
    for key, who, bib in PUBLIC:
        c = cert["public"][key]
        rows.append("%d & %d & %d & %s & %s~\\cite{%s} \\\\" % (c["F"], c["E"], c["V"], c["um_1L"], who, bib))
    out["gen_public.tex"] = "\n".join(rows)
    P = [[x * (10 ** 13 // d) for x in (a, b, c)] for a, b, c, d in load("data/solids/solid_112.json")["planes"]]  # 10^13 is a multiple of every d
    half = (len(P) + 1) // 2
    out["gen_planes112.tex"] = "\n".join(" & ".join("%d & %s" % (i, " & ".join("$%d$" % x for x in P[i])) for i in (k, k + half)) + " \\\\" for k in range(half))
    return out


def curves():
    cert = load("data/results/frontier_certificate.json")["core"]
    est = load("data/results/face_offset_estimate.json")["solids"]
    pts = lambda d: " ".join("(%s,%s)" % p for p in d)  # noqa: E731
    return {"gen_curves.tex": "\n".join((
        "\\def\\ptsCentre{%s}" % pts((f, cut(cert["own"]["faces_%d" % f]["um_1L"])) for f in SIZES),
        "\\def\\ptsOffset{%s}" % pts((f, est["solid_%d" % f]["all_faces_offset_um_at_one_litre"]) for f in SIZES),
        "\\def\\ptsPublic{%s}" % pts((cert["public"][k]["F"], cut(cert["public"][k]["um_1L"])) for k, _, _ in PUBLIC)))}


def drawings():
    """orthographic views of four solids at rest: from the side (upper row) and from below (lower row)"""
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))  # noqa: E731
    cross = lambda a, b: (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])  # noqa: E731
    unit = lambda a: tuple(x / math.sqrt(dot(a, a)) for x in a)  # noqa: E731
    out = ["\\begin{tikzpicture}[line join=round,line width=0.18pt,x=0.0198cm,y=0.0198cm]"]
    for col, f in enumerate((112, 118, 150, 200)):
        d = load("data/solids/solid_%d.json" % f)
        X, loops = geometry([tuple(p) for p in d["planes"]])[:2]
        X = [tuple(map(float, x)) for x in X]
        N = [unit(p[:3]) for p in d["planes"]]
        z = tuple(-x for x in N[d["stable_face"]])
        top = X[d["unstable_corner"]]
        x = unit(tuple(a - dot(top, z) * b for a, b in zip(top, z)))
        y = cross(z, x)
        for row, (az, el) in enumerate(((-0.62, 0.30), (-0.62, -1.05))):
            eye = (math.sin(az) * math.cos(el), -math.cos(az) * math.cos(el), math.sin(el))
            right = (math.cos(az), math.sin(az), 0.0)
            up = cross(eye, right)
            world = lambda v: (dot(v, x), dot(v, y), dot(v, z))  # noqa: E731
            flat = [(dot(world(v), right) + 212 * col, dot(world(v), up) - 178 * row) for v in X]
            for i, loop in enumerate(loops):
                n = world(N[i])
                if dot(n, eye) <= 0:
                    continue
                tone = round(100 * min(1, 0.42 + 0.40 * max(0, dot(n, unit((-0.35, -0.55, 0.9)))) + 0.22 * dot(n, eye)))
                fill = "restface" if i == d["stable_face"] else "black!%d" % (100 - tone)
                out.append("\\filldraw[fill=%s,draw=black!75] %s -- cycle;" % (fill, " -- ".join("(%.1f,%.1f)" % flat[k] for k in loop)))
            p = flat[d["unstable_corner"]]
            out.append("\\filldraw[fill=topcorner,draw=white,line width=0.4pt] (%.1f,%.1f) circle[radius=2.6pt];" % p)
        out.append("\\node[font=\\small] at (%d,-292) {%d faces};" % (212 * col, f))
    return {"gen_solids.tex": "\n".join(out + ["\\end{tikzpicture}"])}


if __name__ == "__main__":
    for name, text in {**tables(), **curves(), **drawings()}.items():
        (ROOT / "paper" / name).write_text(text + "\n", encoding="utf-8")
        print(name, len(text))
