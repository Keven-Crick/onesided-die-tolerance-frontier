Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0

# Lean census of the 111-face solid

Lean 4.37.0, core library only, no packages. `Vec3`, `Polytope` and `Equilibrium` hold the general definitions and lemmas. `DataS111` holds the 111 integer planes, 218 corners and 327 edges, and the proof of the census.

- `s111_exact_equilibrium_census`: at the centroid, face 0 is stable, corner 58 is unstable, and no other face, edge or corner is an equilibrium.
- `s111_census_1_0_1_in_sharp_ball`: the same for every centre within `28877982828848554993227494 / 10^30` of the centroid, in the length unit of the plane table.

Not formalized: that the 432 tetrahedra of the fan decomposition fill the solid exactly (the centroid is defined as their weighted mean), and the conversion of the radius to one litre.

Build: `lake --wfail build OneSidedDieCert`, then `lake --wfail build Audit`. Replay: `lake env leanchecker --fresh OneSidedDieCert` and the same for `Audit`.
