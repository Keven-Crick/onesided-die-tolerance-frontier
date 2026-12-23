#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""
Verifier for the whole package. Standard library only, one to three minutes on one core.

    python3 -B repro/verify_all.py            all checks and negative controls
    python3 -B repro/verify_all.py --full     also repeat the three exact certifiers and the test of the
                                              estimated worst face offsets (about ten more minutes)

Every check is afterwards run on deliberately damaged copies of the package, which it has to reject for the
right reason. The Lean proof is not rebuilt; src/lean/README.md gives the commands.
Prints one JSON summary. Exit status 0 means that everything passed.
"""
import ast
import functools
import hashlib
import json
import math
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "src"))
import frontier_certifier as fc  # noqa: E402

fc.solid = functools.lru_cache(maxsize=None)(fc.solid)
import build_data  # noqa: E402
import face_offset_estimate as offsets  # noqa: E402
import make_tables  # noqa: E402

SIZES = make_tables.SIZES
NAMES = ["solid_%d" % f for f in (111,) + SIZES]
RESULTS = {"frontier": "frontier_certificate.json", "public_solids": "public_solids_check.json", "solid111": "solid111_certificate.json"}
AXIOMS = {"none", "propext", "Quot.sound", "Classical.choice"}
# Internal labels, machine names and tool names. The character classes keep this file from matching itself.
FORBIDDEN = re.compile(
    r"\bR[E]-?\d{3,}|\bB[D]F?-\d|\bP[O]S-?\d|\bK[G][ _]?#?\d|\b[Gg][Pp]\d\d|\be[x]p-[0-9a-f]{6}|\b[mM]1[3][-_]|\bsilo[n]\b|\bcb[s]\b"
    r"|\b(ov[h]|spar[k]|ace[r]|hiv[e]|ay[n]-thor|vapc[d]|inkforg[e]|unity-rela[y])\b|/hom[e]/|Connecte[d] Teams|\bRe[s]earch_Lab"
    r"|\b(clau[d]e|gemin[i]|op[u]s|gro[k]|chatgp[t])\b|\bgp[t]-|this_missio[n]", re.I)
BOILERPLATE = re.compile(r"\bpriorit[y]\s+(?:is\s+)?unassesse[d]\b", re.I)


class Bad(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Bad(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(root, rel):
    return json.loads((root / rel).read_text(encoding="utf-8"))


def files(root):
    return sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if (p.is_file() or p.is_symlink()) and p.relative_to(root).parts[0] != ".git")


def digest(core):
    return sha(json.dumps(core, sort_keys=True, separators=(",", ":")).encode())


def at_pointer(obj, pointer):
    for key in pointer.split("/")[1:]:
        obj = obj[int(key)] if isinstance(obj, list) else obj[key]
    return obj


# ---------------------------------------------------------------- package

def check_sums(root):
    want = {}
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        h, rel = line.split("  ", 1)
        need(re.fullmatch(r"[0-9a-f]{64}", h) and rel not in want, "malformed or duplicate checksum line: " + rel)
        want[rel] = h
    have = set(files(root)) - {"SHA256SUMS"}
    need(have == set(want), "file set differs from SHA256SUMS: %s" % sorted(have ^ set(want))[:5])
    for rel, h in want.items():
        need(sha((root / rel).read_bytes()) == h, "checksum mismatch: " + rel)
    return "%d files" % len(want)


def check_hygiene(root):
    for rel in files(root):
        need(not (root / rel).is_symlink(), "symlink in package: " + rel)
        need(".github" not in rel.split("/"), "workflow directory present: " + rel)
        need("__pycache__" not in rel and not rel.endswith(".pyc"), "bytecode present: " + rel)
        need(not FORBIDDEN.search(rel), "internal label in file name: " + rel)
        if rel.endswith((".pdf", ".binary.stl")):
            continue
        for n, line in enumerate((root / rel).read_text(encoding="utf-8").splitlines(), 1):
            m = FORBIDDEN.search(line)
            need(not m, "internal label %r at %s:%d" % (m and m.group(0), rel, n))
            need(not BOILERPLATE.search(line), "boilerplate phrase at %s:%d" % (rel, n))
    meta = load(root, ".zenodo.json")
    need(set(meta) == {"title", "description", "upload_type", "publication_type", "creators", "license", "version", "keywords"}, ".zenodo.json keys")
    need(meta["description"].startswith("Version %s." % meta["version"]), ".zenodo.json description")
    return "no internal labels, workflows, symlinks or bytecode"


# ---------------------------------------------------------------- receipts, sources, Lean

def structure(src):
    """hash of the syntax tree with string constants blanked and docstrings dropped"""
    out = []

    def isdoc(s):
        return isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str)

    def walk(n):
        if isinstance(n, ast.AST):
            out.append("(" + type(n).__name__)
            for f in n._fields:
                v = getattr(n, f, None)
                if f in ("kind", "type_comment", "type_params", "type_ignores", "ctx") or v is None or v == []:
                    continue
                if f == "body" and isinstance(v, list):
                    v = [s for s in v if not isdoc(s)]
                if isinstance(n, ast.Constant) and f == "value":
                    out.append("S" if isinstance(v, str) else type(v).__name__ + repr(v))
                    continue
                out.append(f)
                walk(v)
            out.append(")")
        elif isinstance(n, list):
            out.append("[")
            for x in n:
                walk(x)
            out.append("]")
        else:
            out.append(repr(n))

    walk(ast.parse(src))
    return sha("\x1f".join(out).encode())


def check_receipts(root):
    rc = load(root, "repro/receipts/dual_isa_receipts.json")
    need({c["name"] for c in rc["computations"]} == set(RESULTS) and len(rc["computations"]) == 3, "computation list")
    for c in rc["computations"]:
        name = c["name"]
        for group in ("original_runs", "published_source_runs"):
            need([r["isa"] for r in c[group]] == ["x86_64", "aarch64"], name + ": need one run on each architecture")
            need(all(r["verdict"] == "PASS" for r in c[group]), name + ": a run did not pass")
            need(len({r["canonical_digest"] for r in c[group]}) == 1, name + ": digests differ between architectures")
        if name != "public_solids":
            need(c["original_runs"][0]["canonical_digest"] == c["published_source_runs"][0]["canonical_digest"], name + ": published source gives another digest")
        for r in c["published_source_runs"]:
            raw = (root / r["result_file"]).read_bytes()
            need(sha(raw) == r["result_sha256"], "%s: result hash mismatch on %s" % (name, r["isa"]))
            d = json.loads(raw)
            need(d["verdict"] == "PASS" and d["complete"] is True and d["isa"] == r["isa"], name + ": result file is for another run or did not pass")
            need(digest(d["core"]) == d["canonical_digest"] == r["canonical_digest"], name + ": digest does not recompute from the result")
        src = (root / c["script"]).read_bytes()
        need(sha(src) == c["published_script_sha256"], name + ": source hash mismatch")
        need(structure(src.decode()) == c["source_structure_sha256"], name + ": code structure differs from the original script")
    front, comp, s111 = (load(root, "data/results/" + RESULTS[k])["core"] for k in ("frontier", "public_solids", "solid111"))
    shared = [k for k in comp if k in front["public"]]
    need(len(shared) == 4 and all(comp[k]["um_1L_floor"] == front["public"][k]["um_1L_floor"] for k in shared), "the two programs disagree on a public solid")
    need(comp["this_work_111"]["um_1L_floor"] == s111["radius"]["um_1L_floor"], "the two programs disagree on the 111-face solid")
    for k, v in front["own"].items():
        need(v["census"] == [1, 0, 1] == v["centre_at_0_999"] and v["nearest_change"]["census"] != [1, 0, 1] and v["nearest_change"]["rank"] == 0
             and v["moved_plane"]["census"] != [1, 0, 1] and "zero" in v["centre_on_the_limit"] and v["um_1L"] == v["um_1L_census"], k + ": a control did not behave")
    ctl = {k: v for k, v in front["controls"].items() if k != "cube"}
    need(front["controls"]["cube"] == [6, 12, 8] and len(ctl) == 18 and all(isinstance(v, str) for v in ctl.values()), "controls of the frontier run")
    return "12 runs on two architectures, 6 result digests recomputed, 3 published sources match the original structure"


def check_lean(root):
    r = load(root, "repro/receipts/dual_isa_receipts.json")["lean"]
    base = root / r["directory"]
    have = {p.relative_to(base).as_posix() for p in base.rglob("*") if p.is_file()}
    need(have == set(r["files_sha256"]) | {"README.md"}, "files in the Lean directory")
    for rel, h in r["files_sha256"].items():
        need(sha((base / rel).read_bytes()) == h, "Lean file differs from the verified one: " + rel)
    for d in r["runs"]:
        need(d["verdict"] == "PASS" and d["theorem_count"] == 108 and d["errors_count"] == d["warnings_count"] == 0 and "4.37.0" in d["lean_version"], "Lean run was not clean")
        need(all(d[k] is True for k in ("audit_axioms_ok", "lake_build_lib_ok", "lake_build_audit_ok", "leanchecker_fresh_lib_ok", "leanchecker_fresh_audit_ok")), "Lean run was not clean")
        need(sum(d["axiom_summary"].values()) == 108 and set(", ".join(d["axiom_summary"]).split(", ")) <= AXIOMS, "non-standard axiom")
    need([d["isa"] for d in r["runs"]] == ["x86_64", "aarch64"] and r["runs"][0]["audit_sha256"] == r["runs"][1]["audit_sha256"], "Lean audits differ")
    text = (base / "Audit.lean").read_text(encoding="utf-8")
    need(len(set(re.findall(r"^#print axioms (\S+)$", text, re.M))) == 108, "Audit.lean does not list 108 theorems")
    data = (base / "OneSidedDieCert/DataS111.lean").read_text(encoding="utf-8")
    need(not re.search(r"\b(sorry|axiom|native_decide|unsafe)\b", "".join((base / f).read_text(encoding="utf-8") for f in r["files_sha256"] if f.startswith("OneSidedDieCert"))), "forbidden Lean keyword")
    rows = {tuple(int(x.strip("()")) for x in m) for m in re.findall(r"\(⟨⟨(\(?-?\d+\)?), (\(?-?\d+\)?), (\(?-?\d+\)?)⟩, (\d+)⟩\)", data)}
    need(rows == {tuple(p) for p in load(root, "data/solids/solid_111.json")["planes"]}, "Lean and the data file describe different solids")
    lower = int(load(root, "data/results/solid111_certificate.json")["core"]["solid"]["lower30"])
    need("sharpRadiusNumS111 : Int := %d\n" % (lower - 1) in data, "Lean radius")
    return "10 files match the verified hashes, 108 theorems, same 111 planes"


# ---------------------------------------------------------------- solids

@functools.lru_cache(maxsize=None)
def exact(P):
    V, F, E, T, vol, G = fc.solid(P)
    ctr, b30, dec, ep, acc = fc.census_at(P, V, F, E, G)
    return ctr, fc.radius(b30, vol), dec, acc


def check_solids(root, names=NAMES):
    cert = load(root, "data/results/frontier_certificate.json")["core"]["own"]
    source = {"solid_" + k[6:]: v for k, v in load(root, "data/inputs/frontier_solids.json")["own"].items()}
    source["solid_111"] = [list(map(int, x.split())) for x in (root / "data/inputs/solid_111.planes.txt").read_text().splitlines()]
    s111 = load(root, "data/results/solid111_certificate.json")["core"]
    for name in names:
        d = load(root, "data/solids/%s.json" % name)
        text = (root / ("data/solids/%s.planes.txt" % name)).read_text()
        P = tuple(tuple(p) for p in d["planes"])
        need([list(p) for p in P] == source[name], name + ": planes differ from the input of the certifier")
        need(text == "".join(" ".join(map(str, p)) + "\n" for p in P) and sha(text.encode()) == d["planes_sha256"], name + ": text table differs")
        try:
            ctr, n, dec, acc = exact(P)
            V, F, E, T, vol, G = fc.solid(P)
        except ValueError as err:
            raise Bad("%s: exact hull or census failed: %s" % (name, err))
        need(ctr == [1, 0, 1], "%s: exact census is %s" % (name, ctr))
        need((len(P), len(E), len(V)) == (d["faces"], d["edges"], d["corners"]) and len(E) == 3 * len(P) - 6 and len(V) == 2 * len(P) - 4 and d["faces"] == int(name[6:]), name + ": counts")
        need(str(Q(n, 10 ** 15)) == d["certified_centre_tolerance_exact_lower_bound_um"] and fc.micrometres(n) == d["certified_centre_tolerance_um_at_one_litre"], name + ": tolerance does not recompute")
        want = s111["radius"]["um_1L_floor"] if name == "solid_111" else cert["faces_" + name[6:]]["um_1L_floor"]
        need(str(Q(n, 10 ** 15)) == want, name + ": tolerance differs from the certificate")
        need(acc == ["F%d" % d["stable_face"], "V%d" % d["unstable_corner"]] and list(T[d["unstable_corner"]]) == d["unstable_corner_on_faces"], name + ": equilibrium cells")
        need(dec[1] == "E%d-%d" % tuple(d["nearest_limit"]["edge"]) and dec[2] == "face%d" % d["nearest_limit"]["face"], name + ": nearest limit")
    return "%d solids: hull, two integrations, two censuses and tolerance recomputed exactly" % len(names)


def check_meshes(root, names=NAMES):
    total = 0
    for name in names:
        d = load(root, "data/solids/%s.json" % name)
        lines = (root / ("data/solids/%s.ascii.stl" % name)).read_text().splitlines()
        need(lines[0] == "solid " + name and lines[-1] == "endsolid " + name and len(lines) % 7 == 2, name + ": ASCII layout")
        tris = [tuple(tuple(x.split()[1:]) for x in lines[k + 2:k + 5]) for k in range(1, len(lines) - 1, 7)]
        normals = [tuple(map(float, lines[k].split()[2:])) for k in range(1, len(lines) - 1, 7)]
        corners = sorted({v for t in tris for v in t})
        need(len(corners) == d["corners"], "%s: mesh has %d corners, planes give %d" % (name, len(corners), d["corners"]))
        need(len(tris) == 2 * d["corners"] - 4, "%s: mesh has %d triangles" % (name, len(tris)))
        half = {}
        for i, t in enumerate(tris):
            for a, b in zip(t, t[1:] + t[:1]):
                need((a, b) not in half, name + ": mesh is not a closed oriented surface")
                half[a, b] = i
        need(all((b, a) in half for a, b in half), name + ": mesh is not watertight")
        s, on = float(d["mm_per_table_unit_at_one_litre"]), {}
        planes = [(a, b, c, w * s, math.sqrt(a * a + b * b + c * c)) for a, b, c, w in d["planes"]]
        for v in corners:
            x, y, z = map(float, v)
            slack = [(w - a * x - b * y - c * z) / r for a, b, c, w, r in planes]
            on[v] = {i for i, q in enumerate(slack) if abs(q) < 3e-9}
            need(len(on[v]) == 3 and min(slack) > -3e-9, "%s: mesh corner %s is not on exactly three of the planes" % (name, v))
        face = []
        for t, n in zip(tris, normals):
            f = on[t[0]] & on[t[1]] & on[t[2]]
            need(len(f) == 1, name + ": triangle is not in one face")
            face.append(f.pop())
            a, b, c, _, r = planes[face[-1]]
            need(max(abs(n[0] - a / r), abs(n[1] - b / r), abs(n[2] - c / r)) < 1e-9, name + ": normal")
        need(len(set(face)) == d["faces"], "%s: mesh shows %d faces" % (name, len(set(face))))
        need(sum(face[i] != face[half[b, a]] for (a, b), i in half.items()) == 2 * d["edges"], name + ": number of edges in the mesh")
        volume = sum(fc._dot(p, fc._cross(q, r)) for p, q, r in (tuple(tuple(map(float, v)) for v in t) for t in tris)) / 6
        need(abs(volume - 1e6) < 1e-3, "%s: mesh volume is %r cubic millimetres" % (name, volume))
        raw = (root / ("data/solids/%s.binary.stl" % name)).read_bytes()
        need(struct.unpack("<I", raw[80:84])[0] == len(tris) and len(raw) == 84 + 50 * len(tris), name + ": binary size")
        f32 = lambda x: struct.unpack("<f", struct.pack("<f", float(x)))[0]  # noqa: E731
        for i, t in enumerate(tris):
            q = struct.unpack("<12fH", raw[84 + 50 * i:134 + 50 * i])
            need(q[3:12] == tuple(f32(x) for v in t for x in v), "%s: binary and ASCII meshes differ in triangle %d" % (name, i))
        need(len({raw[84 + 50 * i + 12 * k:96 + 50 * i + 12 * k] for i in range(len(tris)) for k in (1, 2, 3)}) == d["corners"], name + ": corners merge in the binary mesh")
        total += len(tris)
    return "%d solids in two formats, %d triangles: closed, oriented, one litre, corners on the exact planes" % (len(names), total)


def check_estimates(root, names=NAMES):
    doc = load(root, "data/results/face_offset_estimate.json")["solids"]
    need(sorted(doc) == sorted(NAMES), "list of estimates")
    for name in names:
        d = load(root, "data/solids/%s.json" % name)
        e, signs, cell, vol = offsets.estimate(tuple(tuple(p) for p in d["planes"]))
        um = e * 1e5 / float(vol) ** (1 / 3)
        got = doc[name]["all_faces_offset_um_at_one_litre"]
        need(abs(got / um - 1) < 1e-4 and got == d["estimated_all_faces_offset_um_at_one_litre"], "%s: face estimate recomputes to %.5g" % (name, um))
        t = doc[name]["exact_census_at_worst_pattern"]
        need(t["0.95"] == [1, 0, 1] and t[max(t)] != [1, 0, 1], name + ": test of the worst pattern")
    fit = build_data.fit_document(load(root, "data/results/frontier_certificate.json")["core"], load(root, "data/results/search_notes.json"))
    need(fit == load(root, "data/results/empirical_fit.json"), "empirical fit does not recompute")
    return "%d linear estimates and the empirical fit recomputed" % len(names)


# ---------------------------------------------------------------- paper and viewer

def quoted(value, how):
    if how == "exact":
        return str(value)
    if how == "prefix":
        return value[:16]
    kind, digits = how.split(":")
    if kind == "range":
        return "%.0f to %.0f" % (value["smallest"], value["largest"])
    q = Q(str(value)) * 10 ** int(digits)
    n = str(round(q) if kind == "round" else math.floor(q)).rjust(int(digits) + 1, "0")
    return n if digits == "0" else n[:-int(digits)] + "." + n[-int(digits):]


def paper_text(root):
    tex = (root / "paper/main.tex").read_text(encoding="utf-8")
    tex = tex[tex.index("\\begin{abstract}"):]
    tex = re.sub(r"(?s)\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", "", tex)
    return re.sub(r"p\{[\d.]+\\textwidth\}|\\hspace\*?\{[^}]*\}", "", tex)


def check_headlines(root):
    doc = load(root, "data/results/headline_values.json")
    text = paper_text(root)
    tables = "".join((root / "paper" / f).read_text(encoding="utf-8") for f in ("gen_frontier.tex", "gen_public.tex"))
    for e in doc["entries"]:
        got = quoted(at_pointer(load(root, e["file"]), e["pointer"]), e["as"])
        need(got == e["quote"], "headline value differs: %s%s gives %s, quoted %s" % (e["file"], e["pointer"], got, e["quote"]))
        need(re.search(r"(?<![\d.])%s(?![\d]|\.\d)" % re.escape(e["quote"]), text + tables), "quoted value is not in the paper: " + e["quote"])
    known = {e["quote"] for e in doc["entries"]} | set(doc["fixed_by_definition"])
    loose = set(re.findall(r"(?<![\w.])\d+\.\d+(?:\.\d+)?", text)) - known
    need(not loose, "number in the paper without a source: %s" % sorted(loose))
    return "%d quoted values recomputed; no decimal number in the text without a source" % len(doc["entries"])


def check_tables(root):
    make_tables.ROOT = root
    try:
        want = {**make_tables.tables(), **make_tables.curves()}
    finally:
        make_tables.ROOT = HERE
    for name, text in want.items():
        need((root / "paper" / name).read_text(encoding="utf-8") == text + "\n", "generated table differs: " + name)
    return "%d generated tables of the paper match the data" % len(want)


def check_viewer(root):
    page = (root / "viz/index.html").read_text(encoding="utf-8")
    need(not re.search(r"(?:src|href)\s*=|url\(|@import|fetch\(|XMLHttpRequest|https?://(?!www\.w3\.org/2000/svg)", page.replace("a.href = URL", "")), "viewer refers to an external resource")
    tables = dict(re.findall(r'<script type="application/json" id="t(\d+)">(.*?)</script>', page, re.S))
    need(sorted(map(int, tables)) == list(SIZES), "viewer does not hold exactly the fourteen solids")
    for f, text in tables.items():
        need(text == (root / ("data/solids/solid_%s.json" % f)).read_text(encoding="utf-8"), "viewer table differs: solid_" + f)
    meshes = json.loads(re.search(r'id="meshes">(.*?)</script>', page, re.S).group(1), parse_float=str)
    for m in meshes:
        d = load(root, "data/solids/solid_%d.json" % m["faces"])
        lines = (root / ("data/solids/solid_%d.ascii.stl" % m["faces"])).read_text().splitlines()
        got = [tuple(m["corners"][i]) for f in m["loops"] for k in range(1, len(f) - 1) for i in (f[0], f[k], f[k + 1])]
        need(got == [tuple(x.split()[1:]) for x in lines if x.startswith("  vertex")], "viewer mesh differs: solid_%d" % m["faces"])
        need(m["tol"] == d["certified_centre_tolerance_um_at_one_litre"] and float(m["acc"]) == d["estimated_all_faces_offset_um_at_one_litre"], "viewer value differs: solid_%d" % m["faces"])
    need("not certified" in page and "not a machining tolerance" in page and "not proven optimal" in page, "viewer lacks a scope statement")
    return "one file without external resources; 14 tables and meshes equal to data/solids"


# ---------------------------------------------------------------- negative controls

def edit_json(root, rel, fn):
    d = load(root, rel)
    fn(d)
    (root / rel).write_text(json.dumps(d), encoding="utf-8")


def edit_text(root, rel, old, new):
    text = (root / rel).read_text(encoding="utf-8")
    if old not in text:
        raise RuntimeError("negative control is stale: %r not in %s" % (old, rel))
    (root / rel).write_text(text.replace(old, new, 1), encoding="utf-8")


def forge(root, both=True):
    """raise one tolerance and repair every hash that depends on it, except on the other architecture if not both"""
    rel = "repro/receipts/dual_isa_receipts.json"
    rc = load(root, rel)
    for r in rc["computations"][0]["published_source_runs"][:2 if both else 1]:
        d = load(root, r["result_file"])
        d["core"]["own"]["faces_112"]["um_1L"] = "28.736690"
        d["canonical_digest"] = r["canonical_digest"] = digest(d["core"])
        (root / r["result_file"]).write_text(json.dumps(d))
        r["result_sha256"] = sha((root / r["result_file"]).read_bytes())
    (root / rel).write_text(json.dumps(rc))


def move_plane(root):
    """move the plane named in the certificate by the recorded small offset, consistently in all tables"""
    c = load(root, "data/results/frontier_certificate.json")["core"]["own"]["faces_112"]["moved_plane"]
    sign, den = (1 if c["offset"][0] == "+" else -1), int(c["offset"].split("/")[1])

    def fn(rows):
        a, b, g, w = rows[c["plane"]]
        rows[c["plane"]] = [a * den, b * den, g * den, w * den + sign * w]
    edit_json(root, "data/inputs/frontier_solids.json", lambda d: fn(d["own"]["faces_112"]))
    edit_json(root, "data/solids/solid_112.json", lambda d: fn(d["planes"]))
    text = "".join(" ".join(map(str, p)) + "\n" for p in load(root, "data/solids/solid_112.json")["planes"])
    (root / "data/solids/solid_112.planes.txt").write_text(text)
    edit_json(root, "data/solids/solid_112.json", lambda d: d.update(planes_sha256=sha(text.encode())))


def drop_triangle(root):
    p = root / "data/solids/solid_112.ascii.stl"
    x = p.read_text().splitlines()
    p.write_text("\n".join(x[:1] + x[8:]) + "\n")


def flip_triangle(root):
    p = root / "data/solids/solid_112.ascii.stl"
    x = p.read_text().splitlines()
    x[3], x[4] = x[4], x[3]
    p.write_text("\n".join(x) + "\n")


def shift_corner(root):
    p = root / "data/solids/solid_112.ascii.stl"
    text = p.read_text()
    v = next(x for x in text.splitlines() if x.startswith("  vertex"))
    w = v.split()
    w[1] = "%.9f" % (float(w[1]) + 1e-6)
    p.write_text(text.replace(v, "  " + " ".join(w)))


ONE = ["solid_112"]
CONTROLS = [
    ("changed_byte", check_sums, lambda r: edit_text(r, "data/solids/solid_150.planes.txt", "1", "2"), "checksum mismatch"),
    ("unlisted_file", check_sums, lambda r: (r / "extra.txt").write_text("x"), "file set differs"),
    ("workflow_directory", check_hygiene, lambda r: ((r / ".github/workflows").mkdir(parents=True), (r / ".github/workflows/ci.yml").write_text("on: push")), "workflow directory"),
    ("internal_label", check_hygiene, lambda r: (r / "note.md").write_text("see " + "R" + "E-1234"), "internal label"),
    ("boilerplate_phrase", check_hygiene, lambda r: (r / "note.md").write_text("Priority is " + "unassessed."), "boilerplate phrase"),
    ("changed_result", check_receipts, lambda r: edit_text(r, "data/results/frontier_certificate.json", "18.736690", "28.736690"), "result hash mismatch"),
    ("forged_result_with_new_hashes", check_receipts, forge, "published source gives another digest"),
    ("one_architecture_differs", check_receipts, lambda r: forge(r, False), "digests differ between architectures"),
    ("changed_code", check_receipts, lambda r: edit_text(r, "src/frontier_certifier.py", "m > 0", "m >= 0"), "source hash mismatch"),
    ("changed_lean_proof", check_lean, lambda r: edit_text(r, "src/lean/OneSidedDieCert/DataS111.lean", "theorem", "theorem "), "Lean file differs"),
    ("one_plane_moved_by_1_in_2000", lambda r: check_solids(r, ONE), move_plane, "exact census is"),
    ("tolerance_overstated", lambda r: check_solids(r, ONE), lambda r: edit_text(r, "data/solids/solid_112.json", '"18.736690"', '"18.736691"'), "tolerance does not recompute"),
    ("wrong_stable_face", lambda r: check_solids(r, ONE), lambda r: edit_text(r, "data/solids/solid_112.json", '"stable_face": 0', '"stable_face": 1'), "equilibrium cells"),
    ("triangle_missing", lambda r: check_meshes(r, ONE), drop_triangle, "triangles"),
    ("triangle_flipped", lambda r: check_meshes(r, ONE), flip_triangle, "closed oriented surface"),
    ("corner_moved_by_one_nanometre", lambda r: check_meshes(r, ONE), shift_corner, "not on exactly three of the planes"),
    ("face_estimate_overstated", lambda r: check_estimates(r, ONE), lambda r: edit_text(r, "data/results/face_offset_estimate.json", "0.40408", "0.50408"), "face estimate recomputes"),
    ("fit_changed", lambda r: check_estimates(r, []), lambda r: edit_text(r, "data/results/empirical_fit.json", "2.08", "1.08"), "empirical fit"),
    ("wrong_headline", check_headlines, lambda r: edit_text(r, "data/results/headline_values.json", '"5.35"', '"6.35"'), "headline value differs"),
    ("extra_number_in_paper", check_headlines, lambda r: edit_text(r, "paper/main.tex", "\\section{Introduction}", "\\section{Introduction} 9.87"), "without a source"),
    ("paper_number_changed", check_headlines, lambda r: edit_text(r, "paper/main.tex", "$252.5$", "$253.5$"), "not in the paper"),
    ("table_changed", check_tables, lambda r: edit_text(r, "paper/gen_frontier.tex", "883.994529", "893.994529"), "generated table differs"),
    ("viewer_table_changed", check_viewer, lambda r: edit_text(r, "viz/index.html", "9822230906255", "9822230906256"), "viewer table differs"),
    ("viewer_loads_script", check_viewer, lambda r: edit_text(r, "viz/index.html", "</head>", '<script src="x.js"></script></head>'), "external resource"),
]
CHECKS = [("checksums", check_sums), ("hygiene", check_hygiene), ("receipts", check_receipts), ("lean", check_lean), ("solids", check_solids), ("meshes", check_meshes),
          ("estimates", check_estimates), ("headline_values", check_headlines), ("tables", check_tables), ("viewer", check_viewer)]


def run_controls(root):
    out = {}
    for name, check, damage, expect in CONTROLS:
        with tempfile.TemporaryDirectory(prefix="one-sided-die-") as tmp:
            copy = Path(tmp) / "pkg"
            shutil.copytree(root, copy, ignore=shutil.ignore_patterns(".git"))
            for p in copy.rglob("*"):
                p.chmod(p.stat().st_mode | 0o200)
            copy.chmod(0o755)
            damage(copy)
            try:
                check(copy)
            except Bad as exc:
                need(expect in str(exc), "control %s: rejected for the wrong reason: %s" % (name, exc))
                out[name] = "rejected: %s" % exc
            else:
                raise Bad("control %s: damaged package was accepted" % name)
    return out


def check_full(root):
    with tempfile.TemporaryDirectory(prefix="one-sided-die-") as tmp:
        for c in load(root, "repro/receipts/dual_isa_receipts.json")["computations"]:
            out = Path(tmp) / (c["name"] + ".json")
            args = [a if not a.startswith("out=") else "out=%s" % out for a in c["arguments"].split()]
            need(subprocess.run([sys.executable, "-I", "-B", c["script"], *args], cwd=root, stdout=subprocess.DEVNULL).returncode == 0, c["name"] + ": run failed")
            need(json.loads(out.read_text())["canonical_digest"] == c["published_source_runs"][0]["canonical_digest"], c["name"] + ": digest differs")
        out = Path(tmp) / "estimate.json"
        need(subprocess.run([sys.executable, "-B", "src/face_offset_estimate.py", "out=%s" % out], cwd=root, stdout=subprocess.DEVNULL).returncode == 0, "estimate failed")
        new, old = json.loads(out.read_text())["solids"], load(root, "data/results/face_offset_estimate.json")["solids"]
        need(all(new[k]["exact_census_at_worst_pattern"] == old[k]["exact_census_at_worst_pattern"] for k in old), "test of the worst pattern differs")
    return "three certifiers and the worst-pattern test repeated"


def main():
    checks = CHECKS + ([("full", check_full)] if "--full" in sys.argv[1:] else [])
    summary, failed = {"verdict": "PASS", "checks": {}, "negative_controls": {}}, []
    for name, check in checks:
        try:
            summary["checks"][name] = "PASS: " + check(HERE)
        except Exception as exc:
            summary["checks"][name] = "FAIL: %s: %s" % (type(exc).__name__, exc)
            failed.append(name)
    if not failed:
        try:
            summary["negative_controls"] = run_controls(HERE)
        except Exception as exc:
            summary["negative_controls"] = "FAIL: %s: %s" % (type(exc).__name__, exc)
            failed.append("negative_controls")
    if failed:
        summary["verdict"], summary["failed"] = "FAIL", failed
    print(json.dumps(summary, indent=1, ensure_ascii=False))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
