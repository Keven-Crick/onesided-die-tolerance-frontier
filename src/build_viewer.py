#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Fill src/viewer_template.html with the fourteen solids and write viz/index.html (one file, no network access).

    python3 -B src/build_viewer.py [out=viz/index.html]
"""
import json
import pathlib
import sys
from fractions import Fraction as Q

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from build_data import geometry  # noqa: E402


def build():
    meshes, tables = [], []
    for path in sorted((ROOT / "data/solids").glob("solid_*.json")):
        text = path.read_text(encoding="utf-8")
        d = json.loads(text)
        if d["faces"] == 111:
            continue
        X, loops, _, _, _, _, _ = geometry([tuple(p) for p in d["planes"]])
        corners = "[" + ",".join("[" + ",".join(v) + "]" for v in X) + "]"
        meshes.append('{"faces":%d,"tol":%s,"acc":%s,"corners":%s,"loops":%s}' % (
            d["faces"], d["certified_centre_tolerance_um_at_one_litre"], d["estimated_all_faces_offset_um_at_one_litre"],
            corners, json.dumps(loops, separators=(",", ":"))))
        tables.append('<script type="application/json" id="t%d">%s</script>' % (d["faces"], text))
    public = json.loads((ROOT / "data/results/frontier_certificate.json").read_text())["core"]["public"]
    ref = max(float(Q(v["um_1L_floor"])) for v in public.values() if v["F"] == 112)
    page = (ROOT / "src/viewer_template.html").read_text(encoding="utf-8")
    for mark, value in (("@@MESHES@@", "[" + ",\n".join(meshes) + "]"), ("@@TABLES@@", "\n".join(tables)), ("@@REFERENCE@@", json.dumps({"um": round(ref, 6)}))):
        if page.count(mark) != 1:
            raise SystemExit("template marker " + mark)
        page = page.replace(mark, value)
    return page


if __name__ == "__main__":
    out = pathlib.Path(next((a[4:] for a in sys.argv[1:] if a.startswith("out=")), ROOT / "viz/index.html"))
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(build(), encoding="utf-8")
    print(out, out.stat().st_size)
