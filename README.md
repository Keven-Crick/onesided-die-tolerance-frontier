# The One-Sided Die Tolerance Frontier

**Fourteen exactly certified homogeneous convex polyhedra with 112 to 200 faces, one stable face and one unstable corner**

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205)), Independent Researcher
**Version:** 1.0.0 (2026-12-23) · **DOI:** 10.5281/zenodo.25552886 · **Concept DOI:** 10.5281/zenodo.25552885 · **License:** Apache-2.0
**Paper:** [`paper/main.pdf`](paper/main.pdf) (14 pages) · **Viewer:** [`viz/index.html`](viz/index.html) (open in any browser, works offline)

These solids are dice that always roll to the same side. They are solid all the way through, with uniform density and no hidden weight. Each has exactly one stable face, one corner on which it can balance, and no edge on which it can balance. The literature calls this *mono-monostatic*.

Such solids are fragile when they have few faces: a tiny shift of the centre of mass gives them a second resting face or balance point. This release measures how much robustness extra faces buy.

## Results

All lengths are for a volume of one litre, about 19 cm across. They grow in proportion to the length of the solid.

| Faces | Edges | Corners | Certified centre tolerance (µm) | Estimated face accuracy needed (µm, not certified) |
|---:|---:|---:|---:|---:|
| 112 | 330 | 220 | 18.736690 | 0.40 |
| 113 | 333 | 222 | 37.244705 | 0.79 |
| 114 | 336 | 224 | 54.767576 | 1.18 |
| 115 | 339 | 226 | 71.630811 | 1.50 |
| 116 | 342 | 228 | 88.095411 | 1.84 |
| 117 | 345 | 230 | 104.460626 | 2.19 |
| 118 | 348 | 232 | 119.513831 | 2.47 |
| 120 | 354 | 236 | 150.015820 | 3.10 |
| 125 | 369 | 246 | 222.263101 | 4.26 |
| 130 | 384 | 256 | 287.376626 | 5.52 |
| 140 | 414 | 276 | 409.230192 | 7.41 |
| 150 | 444 | 296 | 506.511583 | 8.94 |
| 175 | 519 | 346 | 714.485863 | 11.09 |
| 200 | 594 | 396 | 883.994529 | 11.05 |

- **Centre tolerance:** the centre of mass may lie anywhere within this distance of the centroid, and the solid keeps one stable face and one unstable corner. The value is an exact lower bound, rounded down. For every solid in the table a point 0.1 % beyond it already gives a different count.
- **Comparison at 112 faces:** 18.737 µm against 3.500 µm for the best public 112-face solid we measured (Dr.Jo, [10.5281/zenodo.25149617](https://doi.org/10.5281/zenodo.25149617)), a factor of 5.35. The solid with 200 faces reaches 252.5 times that value, but with 88 more faces.
- **A solid with 111 faces** has a centre tolerance of 1.123 µm, and its equilibria are checked by the Lean 4 kernel. It ties the smallest public face count ([submission #333779](https://github.com/lefttosolve2/open-math-agents/pull/333779) by qadmium, opened about eleven hours earlier) and does not improve it.

## Read this before you print one

The certified number assumes a perfect shape and moves only the centre of mass. **It is not a machining tolerance.** By a linear estimate, which is not certified, all faces have to be placed to within 0.4 µm at 112 faces, 2.5 µm at 118, 8.9 µm at 150 and 11 µm at 175 and 200, if every error conspires. Face accuracy, not the centre of mass, limits a physical part. A printed copy may come to rest on other faces.

## What is not claimed

- **Optimality.** These are the best solids found so far. Neither the tolerances nor the face count 111 is proven optimal.
- **The formula.** The centre tolerance follows `1984 µm × (1 − 110.91 / F)` to within 2.08 % from 120 to 200 faces. This is an empirical fit, not a theorem. The search took its first targets from it, so the agreement is not a blind prediction.
- **Independence.** The search started from solids with parts descended from the published 112-face solid by Dr.Jo.
- **Monostable polyhedra.** A monostable solid needs one stable face but may have many unstable points; there 14 faces suffice (Reshetov 2014). That is a different problem.
- **A complete comparison.** The program handles only solids with three faces at every corner. The public solids in submissions [#296967](https://github.com/lefttosolve2/open-math-agents/pull/296967) (112 faces, 164 corners) and [#329611](https://github.com/lefttosolve2/open-math-agents/pull/329611) (111 faces, 179 corners) were not measured. Several public solids were tuned for other kinds of robustness, where they may be better.

## Contents

| Path | Content |
|---|---|
| `data/solids/` | 15 solids: exact integer planes (`.json`, `.planes.txt`) and closed meshes in millimetres at one litre (`.ascii.stl`, `.binary.stl`) |
| `data/inputs/` | input of the certifiers, including ten public solids (see `NOTICE`) |
| `data/results/` | certificates, estimates, fit, and `headline_values.json`, which links every number in the paper to its source |
| `src/` | three exact certifiers, the face estimate, and the scripts that write meshes, tables and viewer; Python standard library only |
| `src/lean/` | Lean 4.37.0 proof for the 111-face solid, core library only, 108 theorems |
| `repro/` | `verify_all.py` and the run records from x86_64 and aarch64 |
| `paper/` | LaTeX source and PDF |
| `viz/` | the interactive viewer, one self-contained file |

A plane `[a, b, c, d]` means `a x + b y + c z <= d`. The meshes are rounded to nine decimals and carry no proof; the integer planes do.

## Verify

```bash
sha256sum --strict -c SHA256SUMS
python3 -B repro/verify_all.py          # one to three minutes
python3 -B repro/verify_all.py --full   # also repeats the complete certifiers, about ten minutes more
```

The verifier recomputes hull, volume, centroid, equilibria and centre tolerance of all 15 solids with integers and fractions, checks the meshes against the planes, recomputes the estimates, checks every quoted number, and confirms that 24 damaged copies of the package are rejected.

| Program | Digest, equal on x86_64 and aarch64 |
|---|---|
| `src/frontier_certifier.py` | `417bd795cee09ca694e20443c475a156827f4a1fa9aa6e50c7e305ba294eb221` |
| `src/solid111_certifier.py` | `c4ceb6ac30346fed2cee298b89f142478cec885c0ee4b4212914ffdd6b2585c5` |
| `src/public_solids_certifier.py` | `ff3e91d8cb0b17cbe2256f6fccb4a6badf92fae4e2cdcc0fe34cb73c6a8a6239` |
| Lean axiom audit | `528db36bad6fb18a15c9585ec1c3d29eb3a5cdcafcdb60c2026ccc3194c8dea8` |

## Related work

Conway and Guy [1966](https://doi.org/10.1137/1008075), Goldberg and Guy [1969](https://doi.org/10.1137/1011014) and Reshetov [2014](https://doi.org/10.1142/s0218195914500022) on monostable polyhedra; Várkonyi and Domokos [2006](https://doi.org/10.1007/bf02984701) on mono-monostatic bodies; Domokos and Lángi [2014](https://doi.org/10.1112/s0025579313000181) on robustness of equilibria; Lángi [2022](https://doi.org/10.1112/blms.12579) on the existence of mono-monostatic polyhedra; Almádi, Dawson and Domokos [2026](https://doi.org/10.1016/j.ijsolstr.2026.114068) on a loaded monostable tetrahedron; Schettini Gherardini [2026](https://arxiv.org/abs/2609.07827) for the first explicit mono-monostatic polyhedron we know of; Dr.Jo [2026](https://doi.org/10.5281/zenodo.25149617) for the 112-face solid. The paper discusses 35 references and describes how the literature was searched.

## Citation and license

See [`CITATION.cff`](CITATION.cff). Apache License 2.0. Plane tables of other authors keep their own terms, listed in [`NOTICE`](NOTICE).
