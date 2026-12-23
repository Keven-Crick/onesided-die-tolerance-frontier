-- Copyright 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
import OneSidedDieCert.Polytope

/-!
# Static Equilibrium Predicates, Conormal Equivalence, and CoM Radius Bounds (`OneSidedDieCert.Equilibrium`)

Pure-`Init` formalization of:
1. Dyadic box enclosures (`DyadicBox`, `InBox`) and exact sign / margin soundness for
   affine functionals (`boxAffineLo_le`, `le_boxAffineHi`, `affine_pos_in_ball`, `affine_neg_in_ball`).
2. Static equilibrium predicates (`IsStableFace`, `IsUnstableVertex`, `IsSaddleEdge`) via
   edge-endpoint and face-edge conormal half-spaces.
3. Exact algebraic conormal / normal-cone / tangent-cone equivalences (`conormal_eq_proj_plane_slack`,
   `vertex_tangent_cone_ascent`, `edge_normal_cone_conormal`).
4. Sound Boolean reflection checkers for an exact `[1, 0, 1]` static equilibrium census,
   sharp fixed-shape CoM displacement lower bounds, and explicit crossing-witness upper bounds.
-/

namespace OneSidedDieCert

/-- Axis-aligned dyadic box `[lx, ux] × [ly, uy] × [lz, uz] / 2^k`. -/
structure DyadicBox where
  lx : Int
  ux : Int
  ly : Int
  uy : Int
  lz : Int
  uz : Int
  k : Nat
  deriving Repr, DecidableEq

/-- Membership of an exact 3D rational point `G` in dyadic box `B`. -/
def InBox (B : DyadicBox) (G : Rat3) : Prop :=
  RatQ.le (RatQ.ofDyadic B.lx B.k) G.x ∧ RatQ.le G.x (RatQ.ofDyadic B.ux B.k) ∧
  RatQ.le (RatQ.ofDyadic B.ly B.k) G.y ∧ RatQ.le G.y (RatQ.ofDyadic B.uy B.k) ∧
  RatQ.le (RatQ.ofDyadic B.lz B.k) G.z ∧ RatQ.le G.z (RatQ.ofDyadic B.uz B.k)

/-- Lower bound of `n · G * 2^B.k` over `G ∈ B`. -/
def boxDotLo (n : Int3) (B : DyadicBox) : Int :=
  (if 0 ≤ n.x then n.x * B.lx else n.x * B.ux) +
  (if 0 ≤ n.y then n.y * B.ly else n.y * B.uy) +
  (if 0 ≤ n.z then n.z * B.lz else n.z * B.uz)

/-- Upper bound of `n · G * 2^B.k` over `G ∈ B`. -/
def boxDotHi (n : Int3) (B : DyadicBox) : Int :=
  (if 0 ≤ n.x then n.x * B.ux else n.x * B.lx) +
  (if 0 ≤ n.y then n.y * B.uy else n.y * B.ly) +
  (if 0 ≤ n.z then n.z * B.uz else n.z * B.lz)

/-- Lower bound of `(n · G + off) * 2^B.k` over `G ∈ B`. -/
def boxAffineLo (n : Int3) (off : Int) (B : DyadicBox) : Int :=
  boxDotLo n B + off * RatQ.pow2 B.k

/-- Upper bound of `(n · G + off) * 2^B.k` over `G ∈ B`. -/
def boxAffineHi (n : Int3) (off : Int) (B : DyadicBox) : Int :=
  boxDotHi n B + off * RatQ.pow2 B.k

private theorem coord_lo_le (c lo hi : Int) (k : Nat) (x : RatQ)
    (hlo : RatQ.le (RatQ.ofDyadic lo k) x) (hhi : RatQ.le x (RatQ.ofDyadic hi k)) :
    RatQ.le (RatQ.ofDyadic (if 0 ≤ c then c * lo else c * hi) k) (RatQ.smulInt c x) := by
  unfold RatQ.le RatQ.ofDyadic at hlo hhi
  unfold RatQ.le RatQ.ofDyadic RatQ.smulInt
  dsimp only at hlo hhi ⊢
  split
  · rename_i hc
    have h := Int.mul_le_mul_of_nonneg_left hlo hc
    have e1 : c * (lo * x.den) = c * lo * x.den := by grind
    have e2 : c * (x.num * RatQ.pow2 k) = c * x.num * RatQ.pow2 k := by grind
    omega
  · rename_i hc
    have hc' : 0 ≤ -c := by omega
    have h := Int.mul_le_mul_of_nonneg_left hhi hc'
    have e1 : (-c) * (x.num * RatQ.pow2 k) = -(c * x.num * RatQ.pow2 k) := by grind
    have e2 : (-c) * (hi * x.den) = -(c * hi * x.den) := by grind
    omega

private theorem le_coord_hi (c lo hi : Int) (k : Nat) (x : RatQ)
    (hlo : RatQ.le (RatQ.ofDyadic lo k) x) (hhi : RatQ.le x (RatQ.ofDyadic hi k)) :
    RatQ.le (RatQ.smulInt c x) (RatQ.ofDyadic (if 0 ≤ c then c * hi else c * lo) k) := by
  unfold RatQ.le RatQ.ofDyadic at hlo hhi
  unfold RatQ.le RatQ.ofDyadic RatQ.smulInt
  dsimp only at hlo hhi ⊢
  split
  · rename_i hc
    have h := Int.mul_le_mul_of_nonneg_left hhi hc
    have e1 : c * (x.num * RatQ.pow2 k) = c * x.num * RatQ.pow2 k := by grind
    have e2 : c * (hi * x.den) = c * hi * x.den := by grind
    omega
  · rename_i hc
    have hc' : 0 ≤ -c := by omega
    have h := Int.mul_le_mul_of_nonneg_left hlo hc'
    have e1 : (-c) * (lo * x.den) = -(c * lo * x.den) := by grind
    have e2 : (-c) * (x.num * RatQ.pow2 k) = -(c * x.num * RatQ.pow2 k) := by grind
    omega

private theorem ofInt_eq_ofDyadic (off : Int) (k : Nat) :
    RatQ.eq (RatQ.ofDyadic (off * RatQ.pow2 k) k) (RatQ.ofInt off) := by
  unfold RatQ.eq RatQ.ofDyadic RatQ.ofInt; dsimp only; omega

/-- Soundness of dyadic box affine lower bound. -/
theorem boxAffineLo_le (n : Int3) (off : Int) (B : DyadicBox) (G : Rat3) (hG : InBox B G) :
    RatQ.le (RatQ.ofDyadic (boxAffineLo n off B) B.k) (Rat3.affineEval n off G) := by
  rcases hG with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
  have hcx := coord_lo_le n.x B.lx B.ux B.k G.x hx1 hx2
  have hcy := coord_lo_le n.y B.ly B.uy B.k G.y hy1 hy2
  have hcz := coord_lo_le n.z B.lz B.uz B.k G.z hz1 hz2
  have hoff : RatQ.le (RatQ.ofDyadic (off * RatQ.pow2 B.k) B.k) (RatQ.ofInt off) :=
    RatQ.le_of_eq_left (ofInt_eq_ofDyadic off B.k) (RatQ.le_refl _)
  have hxy := RatQ.le_of_eq_left (RatQ.ofDyadic_add_eq _ _ B.k).symm (RatQ.add_le_add hcx hcy)
  have hxyz := RatQ.le_of_eq_left (RatQ.ofDyadic_add_eq _ _ B.k).symm (RatQ.add_le_add hxy hcz)
  have hall := RatQ.le_of_eq_left (RatQ.ofDyadic_add_eq _ _ B.k).symm (RatQ.add_le_add hxyz hoff)
  exact hall

/-- Soundness of dyadic box affine upper bound. -/
theorem le_boxAffineHi (n : Int3) (off : Int) (B : DyadicBox) (G : Rat3) (hG : InBox B G) :
    RatQ.le (Rat3.affineEval n off G) (RatQ.ofDyadic (boxAffineHi n off B) B.k) := by
  rcases hG with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
  have hcx := le_coord_hi n.x B.lx B.ux B.k G.x hx1 hx2
  have hcy := le_coord_hi n.y B.ly B.uy B.k G.y hy1 hy2
  have hcz := le_coord_hi n.z B.lz B.uz B.k G.z hz1 hz2
  have hoff : RatQ.le (RatQ.ofInt off) (RatQ.ofDyadic (off * RatQ.pow2 B.k) B.k) := by
    unfold RatQ.le RatQ.ofInt RatQ.ofDyadic; dsimp only; omega
  have hxy := RatQ.le_of_eq_right (RatQ.ofDyadic_add_eq _ _ B.k).symm (RatQ.add_le_add hcx hcy)
  have hxyz := RatQ.le_of_eq_right (RatQ.ofDyadic_add_eq _ _ B.k).symm (RatQ.add_le_add hxy hcz)
  have hall := RatQ.le_of_eq_right (RatQ.ofDyadic_add_eq _ _ B.k).symm (RatQ.add_le_add hxyz hoff)
  exact hall

theorem affine_pos_of_box (n : Int3) (off : Int) (B : DyadicBox) (G : Rat3)
    (hG : InBox B G) (hpos : 0 < boxAffineLo n off B) :
    RatQ.lt RatQ.zero (Rat3.affineEval n off G) := by
  have hlt : RatQ.lt RatQ.zero (RatQ.ofDyadic (boxAffineLo n off B) B.k) := by
    unfold RatQ.lt RatQ.zero RatQ.ofDyadic; dsimp only; omega
  exact RatQ.lt_of_lt_of_le hlt (boxAffineLo_le n off B G hG)

theorem affine_neg_of_box (n : Int3) (off : Int) (B : DyadicBox) (G : Rat3)
    (hG : InBox B G) (hneg : boxAffineHi n off B < 0) :
    RatQ.lt (Rat3.affineEval n off G) RatQ.zero := by
  have hlt : RatQ.lt (RatQ.ofDyadic (boxAffineHi n off B) B.k) RatQ.zero := by
    unfold RatQ.lt RatQ.zero RatQ.ofDyadic; dsimp only; omega
  exact RatQ.lt_of_le_of_lt (le_boxAffineHi n off B G hG) hlt

/-! ## Exact Ball Sign Preservation Around a Dyadic Box -/

/-- Closed Euclidean ball `‖G' - G‖ ≤ rNum / rDen` (`rNum ≥ 0`, `rDen > 0`). -/
def InBallAround (G G' : Rat3) (rNum rDen : Int) (hrDen : 0 < rDen) : Prop :=
  RatQ.le (Rat3.normSq (Rat3.sub G' G))
    ⟨rNum * rNum, rDen * rDen, Int.mul_pos hrDen hrDen⟩

private theorem ratQ_eq_trans {a b c : RatQ} (h1 : RatQ.eq a b) (h2 : RatQ.eq b c) : RatQ.eq a c := by
  unfold RatQ.eq at *
  have hb : b.den ≠ 0 := by have := b.hden; omega
  apply Int.eq_of_mul_eq_mul_right hb
  have e1 : a.num * c.den * b.den = (a.num * b.den) * c.den := by grind
  have e2 : b.num * a.den * c.den = (b.num * c.den) * a.den := by grind
  have e3 : c.num * b.den * a.den = c.num * a.den * b.den := by grind
  rw [e1, h1, e2, h2, e3]

private theorem ratQ_add_eq_congr {a1 a2 b1 b2 : RatQ} (ha : RatQ.eq a1 a2) (hb : RatQ.eq b1 b2) :
    RatQ.eq (RatQ.add a1 b1) (RatQ.add a2 b2) := by
  unfold RatQ.eq RatQ.add at *; dsimp only; grind

private theorem ratQ_smul_sub_add (c : Int) (a b : RatQ) :
    RatQ.eq (RatQ.smulInt c b) (RatQ.add (RatQ.smulInt c a) (RatQ.smulInt c (RatQ.sub b a))) := by
  unfold RatQ.eq RatQ.smulInt RatQ.sub RatQ.add RatQ.neg; dsimp only; grind

/-- Helper: exact `Rat3.sub` linearity of `affineEval`. -/
private theorem affineEval_sub_eq (n : Int3) (off : Int) (G G' : Rat3) :
    let δ := Rat3.sub G' G
    RatQ.eq (Rat3.affineEval n off G')
      (RatQ.add (Rat3.affineEval n off G) (Rat3.affineEval n 0 δ)) := by
  have hx := ratQ_smul_sub_add n.x G.x G'.x
  have hy := ratQ_smul_sub_add n.y G.y G'.y
  have hz := ratQ_smul_sub_add n.z G.z G'.z
  have ho : RatQ.eq (RatQ.ofInt off) (RatQ.add (RatQ.ofInt off) (RatQ.ofInt 0)) := by
    unfold RatQ.eq RatQ.add RatQ.ofInt; dsimp only; omega
  have rearr : ∀ p1 q1 p2 q2 : RatQ,
      RatQ.eq (RatQ.add (RatQ.add p1 q1) (RatQ.add p2 q2))
              (RatQ.add (RatQ.add p1 p2) (RatQ.add q1 q2)) := by
    intro p1 q1 p2 q2
    unfold RatQ.eq RatQ.add; dsimp only; grind
  have hxy := ratQ_eq_trans (ratQ_add_eq_congr hx hy) (rearr _ _ _ _)
  have hxyz := ratQ_eq_trans (ratQ_add_eq_congr hxy hz) (rearr _ _ _ _)
  exact ratQ_eq_trans (ratQ_add_eq_congr hxyz ho) (rearr _ _ _ _)

/-- Helper: `normSq (toHom r)` agrees with `Rat3.normSq r` scaled by `(toHom r).w^2`. -/
private theorem normSq_toHom_eq (r : Rat3) :
    let h := r.toHom
    RatQ.eq (Rat3.normSq r) ⟨Int3.normSq h.vec, h.w * h.w, Int.mul_pos (Rat3.toHom_pos r) (Rat3.toHom_pos r)⟩ := by
  unfold RatQ.eq Rat3.normSq Rat3.toHom RatQ.add RatQ.mul Int3.normSq Int3.dot Hom3.vec
  dsimp only
  grind

/-- Helper: if `‖δ‖ ≤ rNum/rDen`, then `|n · δ| < margin` whenever `rNum^2 ‖n‖^2 < margin^2 rDen^2`. -/
private theorem dot_delta_lt_margin (n : Int3) (δ : Rat3) (rNum rDen marginNum marginDen : Int)
    (hrDen : 0 < rDen) (hmNum : 0 < marginNum) (hmDen : 0 < marginDen)
    (hball : RatQ.le (Rat3.normSq δ) ⟨rNum * rNum, rDen * rDen, Int.mul_pos hrDen hrDen⟩)
    (hstrict : (rNum * rNum) * Int3.normSq n * (marginDen * marginDen) <
               (marginNum * marginNum) * (rDen * rDen)) :
    -(marginNum * δ.toHom.w) < Int3.dot n δ.toHom.vec * marginDen ∧
    Int3.dot n δ.toHom.vec * marginDen < marginNum * δ.toHom.w := by
  let h := δ.toHom
  have hpos : 0 < h.w := Rat3.toHom_pos δ
  have hballHom : Int3.normSq h.vec * (rDen * rDen) ≤ (rNum * rNum) * (h.w * h.w) := by
    have hle := RatQ.le_of_eq_left (normSq_toHom_eq δ).symm hball
    unfold RatQ.le at hle; dsimp only at hle; exact hle
  have hcs := Int3.cauchy_schwarz n h.vec
  have hr2 : 0 < rDen * rDen := Int.mul_pos hrDen hrDen
  have hm2 : 0 < marginDen * marginDen := Int.mul_pos hmDen hmDen
  have hw2 : 0 < h.w * h.w := Int.mul_pos hpos hpos
  have hnn : 0 ≤ Int3.normSq n := Int3.normSq_nonneg n
  have h1 : (Int3.dot n h.vec * Int3.dot n h.vec) * (rDen * rDen * (marginDen * marginDen)) ≤
      Int3.normSq n * (Int3.normSq h.vec * (rDen * rDen)) * (marginDen * marginDen) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hcs (Int.le_of_lt (Int.mul_pos hr2 hm2))
    have e1 : (Int3.normSq n * Int3.normSq h.vec) * (rDen * rDen * (marginDen * marginDen)) =
        Int3.normSq n * (Int3.normSq h.vec * (rDen * rDen)) * (marginDen * marginDen) := by grind
    omega
  have h2 : Int3.normSq n * (Int3.normSq h.vec * (rDen * rDen)) * (marginDen * marginDen) ≤
      Int3.normSq n * ((rNum * rNum) * (h.w * h.w)) * (marginDen * marginDen) :=
    Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hballHom hnn) (Int.le_of_lt hm2)
  have h3 : Int3.normSq n * ((rNum * rNum) * (h.w * h.w)) * (marginDen * marginDen) <
      ((marginNum * marginNum) * (rDen * rDen)) * (h.w * h.w) := by
    have hmul := Int.mul_lt_mul_of_pos_right hstrict hw2
    have e1 : (rNum * rNum) * Int3.normSq n * (marginDen * marginDen) * (h.w * h.w) =
        Int3.normSq n * ((rNum * rNum) * (h.w * h.w)) * (marginDen * marginDen) := by grind
    omega
  have hcomb : ((Int3.dot n h.vec * marginDen) * (Int3.dot n h.vec * marginDen)) * (rDen * rDen) <
      ((marginNum * h.w) * (marginNum * h.w)) * (rDen * rDen) := by
    have e1 : ((Int3.dot n h.vec * marginDen) * (Int3.dot n h.vec * marginDen)) * (rDen * rDen) =
        (Int3.dot n h.vec * Int3.dot n h.vec) * (rDen * rDen * (marginDen * marginDen)) := by grind
    have e2 : ((marginNum * h.w) * (marginNum * h.w)) * (rDen * rDen) =
        ((marginNum * marginNum) * (rDen * rDen)) * (h.w * h.w) := by grind
    omega
  have hsq : (Int3.dot n h.vec * marginDen) * (Int3.dot n h.vec * marginDen) <
      (marginNum * h.w) * (marginNum * h.w) := by
    by_cases hlt : (Int3.dot n h.vec * marginDen) * (Int3.dot n h.vec * marginDen) <
        (marginNum * h.w) * (marginNum * h.w)
    · exact hlt
    · have hge : (marginNum * h.w) * (marginNum * h.w) ≤
          (Int3.dot n h.vec * marginDen) * (Int3.dot n h.vec * marginDen) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hr2)
      omega
  exact Int3.abs_lt_of_sq_lt_sq (Int.mul_pos hmNum hpos) hsq

/-- Strictly positive affine margin around box `B` persists on the entire ball `‖G' - G‖ ≤ rNum / rDen`. -/
theorem affine_pos_in_ball (n : Int3) (off : Int) (B : DyadicBox) (G G' : Rat3)
    (rNum rDen : Int) (hrDen : 0 < rDen)
    (hG : InBox B G) (hball : InBallAround G G' rNum rDen hrDen)
    (hpos : 0 < boxAffineLo n off B)
    (hmargin : (rNum * rNum) * Int3.normSq n * (RatQ.pow2 B.k * RatQ.pow2 B.k) <
               (boxAffineLo n off B * boxAffineLo n off B) * (rDen * rDen)) :
    RatQ.lt RatQ.zero (Rat3.affineEval n off G') := by
  let δ := Rat3.sub G' G
  have hlo := boxAffineLo_le n off B G hG
  have hd := dot_delta_lt_margin n δ rNum rDen (boxAffineLo n off B) (RatQ.pow2 B.k)
    hrDen hpos (RatQ.pow2_pos B.k) hball hmargin
  have hδeq := Rat3.affineEval_toHom n 0 δ
  have hδgt : RatQ.lt (RatQ.neg (RatQ.ofDyadic (boxAffineLo n off B) B.k)) (Rat3.affineEval n 0 δ) := by
    have hlt : RatQ.lt (RatQ.neg (RatQ.ofDyadic (boxAffineLo n off B) B.k))
        ⟨Int3.dot n δ.toHom.vec + 0 * δ.toHom.w, δ.toHom.w, Rat3.toHom_pos δ⟩ := by
      unfold RatQ.lt RatQ.neg RatQ.ofDyadic; dsimp only
      simp only [Int.zero_mul, Int.add_zero, Int.neg_mul]
      exact hd.1
    have hle : RatQ.le ⟨Int3.dot n δ.toHom.vec + 0 * δ.toHom.w, δ.toHom.w, Rat3.toHom_pos δ⟩
        (Rat3.affineEval n 0 δ) :=
      Int.le_of_eq hδeq.symm
    exact RatQ.lt_of_lt_of_le hlt hle
  have hsum : RatQ.lt RatQ.zero (RatQ.add (Rat3.affineEval n off G) (Rat3.affineEval n 0 δ)) := by
    unfold RatQ.le RatQ.ofDyadic at hlo
    unfold RatQ.lt RatQ.neg RatQ.ofDyadic at hδgt
    unfold RatQ.lt RatQ.zero RatQ.add
    dsimp only at hlo hδgt ⊢
    simp only [Int.zero_mul, Int.mul_one]
    have hS : 0 < RatQ.pow2 B.k := RatQ.pow2_pos B.k
    have h1 := Int.mul_le_mul_of_nonneg_right hlo (Int.le_of_lt (Rat3.affineEval n 0 δ).hden)
    have h2 := Int.mul_lt_mul_of_pos_right hδgt (Rat3.affineEval n off G).hden
    have h3 : 0 < ((Rat3.affineEval n off G).num * (Rat3.affineEval n 0 δ).den +
        (Rat3.affineEval n 0 δ).num * (Rat3.affineEval n off G).den) * RatQ.pow2 B.k := by
      have e1 : ((Rat3.affineEval n off G).num * RatQ.pow2 B.k) * (Rat3.affineEval n 0 δ).den =
          ((Rat3.affineEval n off G).num * (Rat3.affineEval n 0 δ).den) * RatQ.pow2 B.k := by grind
      have e2 : ((Rat3.affineEval n 0 δ).num * RatQ.pow2 B.k) * (Rat3.affineEval n off G).den =
          ((Rat3.affineEval n 0 δ).num * (Rat3.affineEval n off G).den) * RatQ.pow2 B.k := by grind
      have e3 : (boxAffineLo n off B * (Rat3.affineEval n off G).den) * (Rat3.affineEval n 0 δ).den =
          boxAffineLo n off B * ((Rat3.affineEval n off G).den * (Rat3.affineEval n 0 δ).den) := by grind
      have e4 : (-boxAffineLo n off B * (Rat3.affineEval n 0 δ).den) * (Rat3.affineEval n off G).den =
          -(boxAffineLo n off B * ((Rat3.affineEval n off G).den * (Rat3.affineEval n 0 δ).den)) := by grind
      rw [Int.add_mul]; omega
    by_cases hgt : 0 < (Rat3.affineEval n off G).num * (Rat3.affineEval n 0 δ).den +
        (Rat3.affineEval n 0 δ).num * (Rat3.affineEval n off G).den
    · exact hgt
    · have hle : (Rat3.affineEval n off G).num * (Rat3.affineEval n 0 δ).den +
          (Rat3.affineEval n 0 δ).num * (Rat3.affineEval n off G).den ≤ 0 := by omega
      have hmul := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hS)
      omega
  have heq := affineEval_sub_eq n off G G'
  have hle : RatQ.le (RatQ.add (Rat3.affineEval n off G) (Rat3.affineEval n 0 δ)) (Rat3.affineEval n off G') :=
    Int.le_of_eq heq.symm
  exact RatQ.lt_of_lt_of_le hsum hle

/-- Strictly negative affine margin around box `B` persists on the entire ball `‖G' - G‖ ≤ rNum / rDen`. -/
theorem affine_neg_in_ball (n : Int3) (off : Int) (B : DyadicBox) (G G' : Rat3)
    (rNum rDen : Int) (hrDen : 0 < rDen)
    (hG : InBox B G) (hball : InBallAround G G' rNum rDen hrDen)
    (hneg : boxAffineHi n off B < 0)
    (hmargin : (rNum * rNum) * Int3.normSq n * (RatQ.pow2 B.k * RatQ.pow2 B.k) <
               (boxAffineHi n off B * boxAffineHi n off B) * (rDen * rDen)) :
    RatQ.lt (Rat3.affineEval n off G') RatQ.zero := by
  let δ := Rat3.sub G' G
  have hhi := le_boxAffineHi n off B G hG
  have hmPos : 0 < -boxAffineHi n off B := by omega
  have hmargin' : (rNum * rNum) * Int3.normSq n * (RatQ.pow2 B.k * RatQ.pow2 B.k) <
      ((-boxAffineHi n off B) * (-boxAffineHi n off B)) * (rDen * rDen) := by
    rw [Int.neg_mul_neg]; exact hmargin
  have hd := dot_delta_lt_margin n δ rNum rDen (-boxAffineHi n off B) (RatQ.pow2 B.k)
    hrDen hmPos (RatQ.pow2_pos B.k) hball hmargin'
  have hδeq := Rat3.affineEval_toHom n 0 δ
  have hδlt : RatQ.lt (Rat3.affineEval n 0 δ) (RatQ.ofDyadic (-boxAffineHi n off B) B.k) := by
    have hlt : RatQ.lt ⟨Int3.dot n δ.toHom.vec + 0 * δ.toHom.w, δ.toHom.w, Rat3.toHom_pos δ⟩
        (RatQ.ofDyadic (-boxAffineHi n off B) B.k) := by
      unfold RatQ.lt RatQ.ofDyadic; dsimp only
      simp only [Int.zero_mul, Int.add_zero]
      exact hd.2
    have hle : RatQ.le (Rat3.affineEval n 0 δ)
        ⟨Int3.dot n δ.toHom.vec + 0 * δ.toHom.w, δ.toHom.w, Rat3.toHom_pos δ⟩ :=
      Int.le_of_eq hδeq
    exact RatQ.lt_of_le_of_lt hle hlt
  have hsum : RatQ.lt (RatQ.add (Rat3.affineEval n off G) (Rat3.affineEval n 0 δ)) RatQ.zero := by
    unfold RatQ.le RatQ.ofDyadic at hhi
    unfold RatQ.lt RatQ.ofDyadic at hδlt
    unfold RatQ.lt RatQ.zero RatQ.add
    dsimp only at hhi hδlt ⊢
    simp only [Int.zero_mul, Int.mul_one]
    have hS : 0 < RatQ.pow2 B.k := RatQ.pow2_pos B.k
    have h1 := Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt (Rat3.affineEval n 0 δ).hden)
    have h2 := Int.mul_lt_mul_of_pos_right hδlt (Rat3.affineEval n off G).hden
    have h3 : ((Rat3.affineEval n off G).num * (Rat3.affineEval n 0 δ).den +
        (Rat3.affineEval n 0 δ).num * (Rat3.affineEval n off G).den) * RatQ.pow2 B.k < 0 := by
      have e1 : ((Rat3.affineEval n off G).num * RatQ.pow2 B.k) * (Rat3.affineEval n 0 δ).den =
          ((Rat3.affineEval n off G).num * (Rat3.affineEval n 0 δ).den) * RatQ.pow2 B.k := by grind
      have e2 : ((Rat3.affineEval n 0 δ).num * RatQ.pow2 B.k) * (Rat3.affineEval n off G).den =
          ((Rat3.affineEval n 0 δ).num * (Rat3.affineEval n off G).den) * RatQ.pow2 B.k := by grind
      have e3 : (boxAffineHi n off B * (Rat3.affineEval n off G).den) * (Rat3.affineEval n 0 δ).den =
          boxAffineHi n off B * ((Rat3.affineEval n off G).den * (Rat3.affineEval n 0 δ).den) := by grind
      have e4 : (-boxAffineHi n off B * (Rat3.affineEval n 0 δ).den) * (Rat3.affineEval n off G).den =
          -(boxAffineHi n off B * ((Rat3.affineEval n off G).den * (Rat3.affineEval n 0 δ).den)) := by grind
      rw [Int.add_mul]; omega
    by_cases hlt : (Rat3.affineEval n off G).num * (Rat3.affineEval n 0 δ).den +
        (Rat3.affineEval n 0 δ).num * (Rat3.affineEval n off G).den < 0
    · exact hlt
    · have hge : 0 ≤ (Rat3.affineEval n off G).num * (Rat3.affineEval n 0 δ).den +
          (Rat3.affineEval n 0 δ).num * (Rat3.affineEval n off G).den := by omega
      have hmul := Int.mul_nonneg hge (Int.le_of_lt hS)
      omega
  have heq := affineEval_sub_eq n off G G'
  have hle : RatQ.le (Rat3.affineEval n off G') (RatQ.add (Rat3.affineEval n off G) (Rat3.affineEval n 0 δ)) :=
    Int.le_of_eq heq
  exact RatQ.lt_of_le_of_lt hle hsum

/-! ## Conormal, Tangent-Cone, and Normal-Cone Algebraic Equivalences -/

/-- Exact BAC–CAB equivalence: edge conormal dot product equals scaled adjacent-plane slack at `projToPlane`. -/
theorem conormal_eq_proj_plane_slack (a b : Plane) (va G : Hom3)
    (ha : Hom3.planeEval a va = 0) (hb : Hom3.planeEval b va = 0) :
    Int3.dot (Int3.cross a.n (Int3.cross a.n b.n)) (Hom3.homDiff G va) =
      va.w * Hom3.planeEval b (Hom3.projToPlane a G) := by
  have hda : Int3.dot a.n va.vec = a.b * va.w := by unfold Hom3.planeEval at ha; omega
  have hdb : Int3.dot b.n va.vec = b.b * va.w := by unfold Hom3.planeEval at hb; omega
  rw [Hom3.planeEval_projToPlane]
  have hdiff : Int3.dot (Int3.cross a.n (Int3.cross a.n b.n)) (Hom3.homDiff G va) =
      va.w * Int3.dot (Int3.cross a.n (Int3.cross a.n b.n)) G.vec -
      G.w * Int3.dot (Int3.cross a.n (Int3.cross a.n b.n)) va.vec := by
    simp only [Hom3.homDiff, Int3.dot, Hom3.vec]; grind
  rw [hdiff]
  have hva : Int3.dot (Int3.cross a.n (Int3.cross a.n b.n)) va.vec =
      (Int3.dot a.n b.n * a.b - Int3.normSq a.n * b.b) * va.w := by
    rw [Int3.bac_cab_self, Int3.dot_sub_left, Int3.dot_smul_left, Int3.dot_smul_left, hda, hdb]
    grind
  rw [hva]; grind

/-- Tangent-cone equivalence at a simple vertex: strict ascent along all 3 edge rays implies strict ascent along every nontrivial nonnegative combination. -/
theorem vertex_tangent_cone_ascent (d1 d2 d3 w : Int3) (c1 c2 c3 : Int)
    (h1 : 0 < Int3.dot d1 w) (h2 : 0 < Int3.dot d2 w) (h3 : 0 < Int3.dot d3 w)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hpos : 0 < c1 + c2 + c3) :
    0 < Int3.dot (Int3.add (Int3.add (Int3.smul c1 d1) (Int3.smul c2 d2)) (Int3.smul c3 d3)) w := by
  rw [Int3.dot_add_left, Int3.dot_add_left, Int3.dot_smul_left, Int3.dot_smul_left, Int3.dot_smul_left]
  have p1 : 0 ≤ c1 * Int3.dot d1 w := Int.mul_nonneg hc1 (Int.le_of_lt h1)
  have p2 : 0 ≤ c2 * Int3.dot d2 w := Int.mul_nonneg hc2 (Int.le_of_lt h2)
  have p3 : 0 ≤ c3 * Int3.dot d3 w := Int.mul_nonneg hc3 (Int.le_of_lt h3)
  by_cases k1 : 0 < c1
  · have q1 := Int.mul_pos k1 h1; omega
  · by_cases k2 : 0 < c2
    · have q2 := Int.mul_pos k2 h2; omega
    · have k3 : 0 < c3 := by omega
      have q3 := Int.mul_pos k3 h3; omega

/-- Normal-cone equivalence at an edge: conormal projections extract the two face-normal weights `(α, β)` with scale `-‖a × b‖^2`. -/
theorem edge_normal_cone_conormal (a b : Int3) (α β : Int) :
    let d := Int3.cross a b
    let w := Int3.add (Int3.smul α a) (Int3.smul β b)
    Int3.dot (Int3.cross a d) w = -β * Int3.normSq d ∧
    Int3.dot (Int3.cross b (Int3.neg d)) w = -α * Int3.normSq d := by
  cases a; cases b
  simp only [Int3.cross, Int3.add, Int3.smul, Int3.dot, Int3.neg, Int3.normSq]
  exact ⟨by grind, by grind⟩

/-! ## Static Equilibrium Predicates (`IsStableFace`, `IsUnstableVertex`, `IsSaddleEdge`) -/

/-- Endpoint hyperplane affine form `d · (G - va) > 0` for directed edge `va → vb`. -/
def epRow (va vb : Hom3) : Int3 × Int :=
  let d := Hom3.homDiff vb va
  (Int3.smul va.w d, -Int3.dot d va.vec)

/-- Face-edge conormal affine form `(pf.n × d) · (G - va) > 0` for CCW edge `va → vb` on face `pf`. -/
def coRow (pf : Plane) (va vb : Hom3) : Int3 × Int :=
  let d := Hom3.homDiff vb va
  let n := Int3.cross pf.n d
  (Int3.smul va.w n, -Int3.dot n va.vec)

/-- Strict positivity of an affine row `(n, off)` at `G : Rat3`. -/
def RowPos (row : Int3 × Int) (G : Rat3) : Prop :=
  RatQ.lt RatQ.zero (Rat3.affineEval row.1 row.2 G)

/-- A face `fi` is a strict stable equilibrium for center of mass `G` iff every incident CCW edge conormal is strictly positive at `G`. -/
def IsStableFace (pTree : NatTree Plane) (vTree : NatTree Hom3) (edges : List EdgeEntry)
    (fi : Nat) (G : Rat3) : Prop :=
  ∃ pf, pTree.lookup fi = some pf ∧
    ∀ e ∈ edges,
      (e.fi = fi → ∃ vu vv, vTree.lookup e.u = some vu ∧ vTree.lookup e.v = some vv ∧
        RowPos (coRow pf vu vv) G) ∧
      (e.fj = fi → ∃ vu vv, vTree.lookup e.u = some vu ∧ vTree.lookup e.v = some vv ∧
        RowPos (coRow pf vv vu) G)

/-- A vertex `u` is a strict unstable equilibrium for center of mass `G` iff every outgoing incident edge endpoint hyperplane is strictly positive at `G`. -/
def IsUnstableVertex (vTree : NatTree Hom3) (edges : List EdgeEntry)
    (u : Nat) (G : Rat3) : Prop :=
  ∀ e ∈ edges,
    (e.u = u → ∃ vu vv, vTree.lookup e.u = some vu ∧ vTree.lookup e.v = some vv ∧
      RowPos (epRow vu vv) G) ∧
    (e.v = u → ∃ vu vv, vTree.lookup e.u = some vu ∧ vTree.lookup e.v = some vv ∧
      RowPos (epRow vv vu) G)

/-- An edge `e = (u, v, fi, fj)` is a strict saddle equilibrium for `G` iff all 4 edge half-spaces (`end u`, `end v`, `co fi`, `co fj`) are strictly positive at `G`. -/
def IsSaddleEdge (pTree : NatTree Plane) (vTree : NatTree Hom3) (e : EdgeEntry) (G : Rat3) : Prop :=
  ∃ vu vv pfi pfj,
    vTree.lookup e.u = some vu ∧ vTree.lookup e.v = some vv ∧
    pTree.lookup e.fi = some pfi ∧ pTree.lookup e.fj = some pfj ∧
    RowPos (epRow vu vv) G ∧ RowPos (coRow pfi vu vv) G ∧
    RowPos (epRow vv vu) G ∧ RowPos (coRow pfj vv vu) G

/-! ## Sound Reflection Checkers for `[1, 0, 1]` Census, CoM Radius Ball, and Crossing Witness -/

def checkRowPosMarginB (B : DyadicBox) (rNum rDen : Int) (row : Int3 × Int) : Bool :=
  let lo := boxAffineLo row.1 row.2 B
  let s := RatQ.pow2 B.k
  decide (0 < lo) &&
    decide ((rNum * rNum) * Int3.normSq row.1 * (s * s) < (lo * lo) * (rDen * rDen))

def checkRowNegMarginB (B : DyadicBox) (rNum rDen : Int) (row : Int3 × Int) : Bool :=
  let hi := boxAffineHi row.1 row.2 B
  let s := RatQ.pow2 B.k
  decide (hi < 0) &&
    decide ((rNum * rNum) * Int3.normSq row.1 * (s * s) < (hi * hi) * (rDen * rDen))

theorem checkRowPosMarginB_sound (B : DyadicBox) (rNum rDen : Int) (hrDen : 0 < rDen)
    (row : Int3 × Int) (h : checkRowPosMarginB B rNum rDen row = true) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen → RowPos row G' := by
  intro G G' hG hball
  simp only [checkRowPosMarginB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact affine_pos_in_ball row.1 row.2 B G G' rNum rDen hrDen hG hball h.1 h.2

theorem checkRowNegMarginB_sound (B : DyadicBox) (rNum rDen : Int) (hrDen : 0 < rDen)
    (row : Int3 × Int) (h : checkRowNegMarginB B rNum rDen row = true) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen → ¬ RowPos row G' := by
  intro G G' hG hball hpos
  simp only [checkRowNegMarginB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hneg := affine_neg_in_ball row.1 row.2 B G G' rNum rDen hrDen hG hball h.1 h.2
  unfold RowPos RatQ.lt RatQ.zero at hpos hneg
  dsimp only at hpos hneg
  omega

/-- Check that every exterior plane keeps the entire CoM ball strictly inside `int(P)`. -/
def checkPlanesBallInteriorB (planes : List Plane) (B : DyadicBox) (rNum rDen : Int) : Bool :=
  planes.all fun p => checkRowPosMarginB B rNum rDen (Int3.neg p.n, p.b)

theorem checkPlanesBallInteriorB_sound (planes : List Plane) (B : DyadicBox) (rNum rDen : Int)
    (hrDen : 0 < rDen) (h : checkPlanesBallInteriorB planes B rNum rDen = true) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen →
      InPolyInt planes G'.toHom := by
  intro G G' hG hball
  refine ⟨Rat3.toHom_pos G', fun p hp => ?_⟩
  have h1 := List.all_eq_true.mp h p hp
  have hpos := checkRowPosMarginB_sound B rNum rDen hrDen (Int3.neg p.n, p.b) h1 G G' hG hball
  have heq := Rat3.affineEval_toHom (Int3.neg p.n) p.b G'
  unfold RowPos RatQ.lt RatQ.zero at hpos
  unfold RatQ.eq at heq
  dsimp only at hpos heq
  have hnum : 0 < (Rat3.affineEval (Int3.neg p.n) p.b G').num := by omega
  have hden : 0 < (Rat3.affineEval (Int3.neg p.n) p.b G').den := (Rat3.affineEval (Int3.neg p.n) p.b G').hden
  have hw : 0 < G'.toHom.w := Rat3.toHom_pos G'
  have hprod : 0 < (Int3.dot (Int3.neg p.n) G'.toHom.vec + p.b * G'.toHom.w) * (Rat3.affineEval (Int3.neg p.n) p.b G').den := by
    rw [← heq]; exact Int.mul_pos hnum hw
  have hsumPos : 0 < Int3.dot (Int3.neg p.n) G'.toHom.vec + p.b * G'.toHom.w := by
    by_cases hp' : 0 < Int3.dot (Int3.neg p.n) G'.toHom.vec + p.b * G'.toHom.w
    · exact hp'
    · have hle : Int3.dot (Int3.neg p.n) G'.toHom.vec + p.b * G'.toHom.w ≤ 0 := by omega
      have hmul := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hden)
      omega
  rw [Int3.dot_neg_left] at hsumPos
  unfold Hom3.planeEval
  omega

/-- Check that `F0` is stable, `V36` is unstable, and NO edge is a saddle throughout the ball around `B`. -/
def checkF0V36NoSaddleB (pTree : NatTree Plane) (vTree : NatTree Hom3) (edges : List EdgeEntry)
    (stableF unstableV : Nat) (B : DyadicBox) (rNum rDen : Int) : Bool :=
  match pTree.lookup stableF with
  | none => false
  | some pS =>
    edges.all fun e =>
      match vTree.lookup e.u, vTree.lookup e.v, pTree.lookup e.fi, pTree.lookup e.fj with
      | some vu, some vv, some pfi, some pfj =>
        let okF1 := if e.fi == stableF then checkRowPosMarginB B rNum rDen (coRow pS vu vv) else true
        let okF2 := if e.fj == stableF then checkRowPosMarginB B rNum rDen (coRow pS vv vu) else true
        let okV1 := if e.u == unstableV then checkRowPosMarginB B rNum rDen (epRow vu vv) else true
        let okV2 := if e.v == unstableV then checkRowPosMarginB B rNum rDen (epRow vv vu) else true
        let noSaddle :=
          checkRowNegMarginB B rNum rDen (epRow vu vv) ||
          checkRowNegMarginB B rNum rDen (coRow pfi vu vv) ||
          checkRowNegMarginB B rNum rDen (epRow vv vu) ||
          checkRowNegMarginB B rNum rDen (coRow pfj vv vu)
        okF1 && okF2 && okV1 && okV2 && noSaddle
      | _, _, _, _ => false

theorem checkF0V36NoSaddleB_sound (pTree : NatTree Plane) (vTree : NatTree Hom3)
    (edges : List EdgeEntry) (stableF unstableV : Nat) (B : DyadicBox)
    (rNum rDen : Int) (hrDen : 0 < rDen)
    (h : checkF0V36NoSaddleB pTree vTree edges stableF unstableV B rNum rDen = true) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen →
      IsStableFace pTree vTree edges stableF G' ∧
      IsUnstableVertex vTree edges unstableV G' ∧
      ∀ e ∈ edges, ¬ IsSaddleEdge pTree vTree e G' := by
  intro G G' hG hball
  unfold checkF0V36NoSaddleB at h
  cases hps : pTree.lookup stableF with
  | none => rw [hps] at h; cases h
  | some pS =>
    rw [hps] at h
    have hall := List.all_eq_true.mp h
    refine ⟨⟨pS, hps, fun e he => ?_⟩, fun e he => ?_, fun e he hsad => ?_⟩
    · have h1 := hall e he
      cases hu : vTree.lookup e.u <;> cases hv : vTree.lookup e.v <;>
        cases hfi : pTree.lookup e.fi <;> cases hfj : pTree.lookup e.fj <;>
        simp [hu, hv, hfi, hfj] at h1
      rename_i vu vv pfi pfj
      refine ⟨fun heq => ?_, fun heq => ?_⟩
      · have hok := h1.1.1.1.1; simp [heq] at hok
        exact ⟨vu, vv, rfl, rfl, checkRowPosMarginB_sound B rNum rDen hrDen _ hok G G' hG hball⟩
      · have hok := h1.1.1.1.2; simp [heq] at hok
        exact ⟨vu, vv, rfl, rfl, checkRowPosMarginB_sound B rNum rDen hrDen _ hok G G' hG hball⟩
    · have h1 := hall e he
      cases hu : vTree.lookup e.u <;> cases hv : vTree.lookup e.v <;>
        cases hfi : pTree.lookup e.fi <;> cases hfj : pTree.lookup e.fj <;>
        simp [hu, hv, hfi, hfj] at h1
      rename_i vu vv pfi pfj
      refine ⟨fun heq => ?_, fun heq => ?_⟩
      · have hok := h1.1.1.2; simp [heq] at hok
        exact ⟨vu, vv, rfl, rfl, checkRowPosMarginB_sound B rNum rDen hrDen _ hok G G' hG hball⟩
      · have hok := h1.1.2; simp [heq] at hok
        exact ⟨vu, vv, rfl, rfl, checkRowPosMarginB_sound B rNum rDen hrDen _ hok G G' hG hball⟩
    · have h1 := hall e he
      rcases hsad with ⟨vu, vv, pfi, pfj, hu, hv, hfi, hfj, r1, r2, r3, r4⟩
      simp [hu, hv, hfi, hfj] at h1
      rcases h1.2 with ((hc | hc) | hc) | hc
      · exact checkRowNegMarginB_sound B rNum rDen hrDen _ hc G G' hG hball r1
      · exact checkRowNegMarginB_sound B rNum rDen hrDen _ hc G G' hG hball r2
      · exact checkRowNegMarginB_sound B rNum rDen hrDen _ hc G G' hG hball r3
      · exact checkRowNegMarginB_sound B rNum rDen hrDen _ hc G G' hG hball r4

/-- Check that every face `fi ≠ stableF` in `0..nFaces-1` has an edge with negative conormal margin `> rNum/rDen`. -/
def checkOtherFacesUnstableB (pTree : NatTree Plane) (vTree : NatTree Hom3)
    (edges : List EdgeEntry) (nFaces stableF : Nat) (B : DyadicBox) (rNum rDen : Int) : Bool :=
  (List.range nFaces).all fun fi =>
    if fi == stableF then true
    else
      match pTree.lookup fi with
      | none => false
      | some pf =>
        edges.any fun e =>
          if e.fi == fi then
            match vTree.lookup e.u, vTree.lookup e.v with
            | some vu, some vv => checkRowNegMarginB B rNum rDen (coRow pf vu vv)
            | _, _ => false
          else if e.fj == fi then
            match vTree.lookup e.u, vTree.lookup e.v with
            | some vu, some vv => checkRowNegMarginB B rNum rDen (coRow pf vv vu)
            | _, _ => false
          else false

theorem checkOtherFacesUnstableB_sound (pTree : NatTree Plane) (vTree : NatTree Hom3)
    (edges : List EdgeEntry) (nFaces stableF : Nat) (B : DyadicBox)
    (rNum rDen : Int) (hrDen : 0 < rDen)
    (h : checkOtherFacesUnstableB pTree vTree edges nFaces stableF B rNum rDen = true) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen →
      ∀ fi, fi < nFaces → fi ≠ stableF → ¬ IsStableFace pTree vTree edges fi G' := by
  intro G G' hG hball fi hfi hne hstab
  have h1 := List.all_eq_true.mp h fi (List.mem_range.mpr hfi)
  rcases hstab with ⟨pf, hpf, hedges⟩
  simp [beq_eq_false_iff_ne.mpr hne, hpf] at h1
  rcases h1 with ⟨e, he, hchk⟩
  by_cases h1e : e.fi = fi
  · simp [h1e] at hchk
    rcases (hedges e he).1 h1e with ⟨vu, vv, hu, hv, hpos⟩
    simp [hu, hv] at hchk
    exact checkRowNegMarginB_sound B rNum rDen hrDen _ hchk G G' hG hball hpos
  · simp [h1e] at hchk
    rcases hchk with ⟨h2e, hchk2⟩
    rcases (hedges e he).2 h2e with ⟨vu, vv, hu, hv, hpos⟩
    simp [hu, hv] at hchk2
    exact checkRowNegMarginB_sound B rNum rDen hrDen _ hchk2 G G' hG hball hpos

/-- Check that every vertex `u ≠ unstableV` in `0..nVerts-1` has an incident edge with negative endpoint margin `> rNum/rDen`. -/
def checkOtherVertsNotUnstableB (vTree : NatTree Hom3) (edges : List EdgeEntry)
    (nVerts unstableV : Nat) (B : DyadicBox) (rNum rDen : Int) : Bool :=
  (List.range nVerts).all fun u =>
    if u == unstableV then true
    else
      edges.any fun e =>
        if e.u == u then
          match vTree.lookup e.u, vTree.lookup e.v with
          | some vu, some vv => checkRowNegMarginB B rNum rDen (epRow vu vv)
          | _, _ => false
        else if e.v == u then
          match vTree.lookup e.u, vTree.lookup e.v with
          | some vu, some vv => checkRowNegMarginB B rNum rDen (epRow vv vu)
          | _, _ => false
        else false

theorem checkOtherVertsNotUnstableB_sound (vTree : NatTree Hom3) (edges : List EdgeEntry)
    (nVerts unstableV : Nat) (B : DyadicBox) (rNum rDen : Int) (hrDen : 0 < rDen)
    (h : checkOtherVertsNotUnstableB vTree edges nVerts unstableV B rNum rDen = true) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen →
      ∀ u, u < nVerts → u ≠ unstableV → ¬ IsUnstableVertex vTree edges u G' := by
  intro G G' hG hball u hu hne hunst
  have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  simp [beq_eq_false_iff_ne.mpr hne] at h1
  rcases h1 with ⟨e, he, hchk⟩
  by_cases h1e : e.u = u
  · simp [h1e] at hchk
    rcases (hunst e he).1 h1e with ⟨vu, vv, hlu, hlv, hpos⟩
    rw [h1e] at hlu
    simp [hlu, hlv] at hchk
    exact checkRowNegMarginB_sound B rNum rDen hrDen _ hchk G G' hG hball hpos
  · simp [h1e] at hchk
    rcases hchk with ⟨h2e, hchk2⟩
    rcases (hunst e he).2 h2e with ⟨vu, vv, hlu, hlv, hpos⟩
    simp [hlu, hlv] at hchk2
    exact checkRowNegMarginB_sound B rNum rDen hrDen _ hchk2 G G' hG hball hpos

/-- Self-ball membership `InBallAround G G rNum rDen` for any `rNum ≥ 0`, `rDen > 0`. -/
theorem inBallAround_self (G : Rat3) (rNum rDen : Int) (hrDen : 0 < rDen) :
    InBallAround G G rNum rDen hrDen := by
  unfold InBallAround Rat3.normSq Rat3.sub RatQ.sub RatQ.neg RatQ.add RatQ.mul RatQ.le
  dsimp only
  have hsq : 0 ≤ rNum * rNum := by
    rcases Int.le_total 0 rNum with h | h
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -rNum := by omega
      have hm := Int.mul_nonneg h' h'
      rw [Int.neg_mul_neg] at hm; exact hm
  have hx : G.x.num * G.x.den + -G.x.num * G.x.den = 0 := by grind
  have hy : G.y.num * G.y.den + -G.y.num * G.y.den = 0 := by grind
  have hz : G.z.num * G.z.den + -G.z.num * G.z.den = 0 := by grind
  rw [hx, hy, hz]
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  have hd : 0 < G.x.den * G.x.den * (G.x.den * G.x.den) *
      (G.y.den * G.y.den * (G.y.den * G.y.den)) *
      (G.z.den * G.z.den * (G.z.den * G.z.den)) := by
    have px := Int.mul_pos (Int.mul_pos G.x.hden G.x.hden) (Int.mul_pos G.x.hden G.x.hden)
    have py := Int.mul_pos (Int.mul_pos G.y.hden G.y.hden) (Int.mul_pos G.y.hden G.y.hden)
    have pz := Int.mul_pos (Int.mul_pos G.z.hden G.z.hden) (Int.mul_pos G.z.hden G.z.hden)
    exact Int.mul_pos (Int.mul_pos px py) pz
  exact Int.mul_nonneg hsq (Int.le_of_lt hd)

/-- Check that an explicit homogeneous point `G_cross` activates vertex `u` and edge `e` and lies strictly within radius `rNum / rDen` of every `G ∈ B`. -/
def checkCrossingWitnessB (pTree : NatTree Plane) (vTree : NatTree Hom3) (edges : List EdgeEntry)
    (u : Nat) (eCross : EdgeEntry) (B : DyadicBox) (Gcross : Hom3) (rNum rDen : Int) : Bool :=
  let s := RatQ.pow2 B.k
  let dx := max (Gcross.x * s - B.lx * Gcross.w).natAbs (Gcross.x * s - B.ux * Gcross.w).natAbs
  let dy := max (Gcross.y * s - B.ly * Gcross.w).natAbs (Gcross.y * s - B.uy * Gcross.w).natAbs
  let dz := max (Gcross.z * s - B.lz * Gcross.w).natAbs (Gcross.z * s - B.uz * Gcross.w).natAbs
  let distSqHi : Int := (dx : Int) * dx + (dy : Int) * dy + (dz : Int) * dz
  let inRad := decide (0 < Gcross.w) &&
    decide (distSqHi * (rDen * rDen) < (rNum * rNum) * (Gcross.w * Gcross.w) * (s * s))
  let rowPosH (row : Int3 × Int) : Bool :=
    decide (0 < Int3.dot row.1 Gcross.vec + row.2 * Gcross.w)
  let okU := edges.all fun e =>
    if e.u == u then
      match vTree.lookup e.u, vTree.lookup e.v with
      | some vu, some vv => rowPosH (epRow vu vv)
      | _, _ => false
    else if e.v == u then
      match vTree.lookup e.u, vTree.lookup e.v with
      | some vu, some vv => rowPosH (epRow vv vu)
      | _, _ => false
    else true
  let okE :=
    match vTree.lookup eCross.u, vTree.lookup eCross.v, pTree.lookup eCross.fi, pTree.lookup eCross.fj with
    | some vu, some vv, some pfi, some pfj =>
      rowPosH (epRow vu vv) && rowPosH (coRow pfi vu vv) &&
      rowPosH (epRow vv vu) && rowPosH (coRow pfj vv vu)
    | _, _, _, _ => false
  inRad && okU && okE

private theorem rowPos_of_hom (row : Int3 × Int) (p : Hom3) (hp : p.Pos)
    (h : 0 < Int3.dot row.1 p.vec + row.2 * p.w) :
    RowPos row (Rat3.ofHom p hp) := by
  unfold RowPos RatQ.lt RatQ.zero Rat3.affineEval Rat3.ofHom RatQ.add RatQ.smulInt RatQ.ofInt
  dsimp only
  unfold Int3.dot Hom3.vec at h
  dsimp only at h
  have h1 : (((row.1.x * p.x * p.w + row.1.y * p.y * p.w) * p.w + row.1.z * p.z * (p.w * p.w)) * 1 +
      row.2 * (p.w * p.w * p.w)) = (row.1.x * p.x + row.1.y * p.y + row.1.z * p.z + row.2 * p.w) * (p.w * p.w) := by
    grind
  have hw2 : 0 < p.w * p.w := Int.mul_pos hp hp
  have hm := Int.mul_pos h hw2
  omega

private theorem coord_diff_sq_le (x gx gw lo hi : Int) (dx : Nat) (k : Nat) (xden : Int)
    (hxden : 0 < xden) (hgw : 0 < gw)
    (hlo : lo * xden ≤ x * RatQ.pow2 k) (hhi : x * RatQ.pow2 k ≤ hi * xden)
    (hd1 : (gx * RatQ.pow2 k - lo * gw).natAbs ≤ dx)
    (hd2 : (gx * RatQ.pow2 k - hi * gw).natAbs ≤ dx) :
    ((gx * xden - x * gw) * RatQ.pow2 k) * ((gx * xden - x * gw) * RatQ.pow2 k) ≤
      ((dx : Int) * dx) * (xden * xden) := by
  have hB : 0 ≤ (dx : Int) * xden := Int.mul_nonneg (Int.natCast_nonneg dx) (Int.le_of_lt hxden)
  have h1 : -((dx : Int)) ≤ gx * RatQ.pow2 k - lo * gw ∧ gx * RatQ.pow2 k - lo * gw ≤ (dx : Int) := by omega
  have h2 : -((dx : Int)) ≤ gx * RatQ.pow2 k - hi * gw ∧ gx * RatQ.pow2 k - hi * gw ≤ (dx : Int) := by omega
  have hlo' : lo * gw * xden ≤ x * RatQ.pow2 k * gw := by
    have hm := Int.mul_le_mul_of_nonneg_right hlo (Int.le_of_lt hgw)
    have e1 : lo * xden * gw = lo * gw * xden := by grind
    omega
  have hhi' : x * RatQ.pow2 k * gw ≤ hi * gw * xden := by
    have hm := Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt hgw)
    have e1 : hi * xden * gw = hi * gw * xden := by grind
    omega
  have hval_eq : (gx * xden - x * gw) * RatQ.pow2 k = gx * RatQ.pow2 k * xden - x * RatQ.pow2 k * gw := by grind
  have hle_hi : (gx * xden - x * gw) * RatQ.pow2 k ≤ (dx : Int) * xden := by
    have hm := Int.mul_le_mul_of_nonneg_right h1.2 (Int.le_of_lt hxden)
    have e1 : (gx * RatQ.pow2 k - lo * gw) * xden = gx * RatQ.pow2 k * xden - lo * gw * xden := by grind
    omega
  have hge_lo : -((dx : Int) * xden) ≤ (gx * xden - x * gw) * RatQ.pow2 k := by
    have hm := Int.mul_le_mul_of_nonneg_right h2.1 (Int.le_of_lt hxden)
    have e1 : (gx * RatQ.pow2 k - hi * gw) * xden = gx * RatQ.pow2 k * xden - hi * gw * xden := by grind
    have e2 : (-(dx : Int)) * xden = -((dx : Int) * xden) := by grind
    omega
  have hsq : ((gx * xden - x * gw) * RatQ.pow2 k) * ((gx * xden - x * gw) * RatQ.pow2 k) ≤
      ((dx : Int) * xden) * ((dx : Int) * xden) := by
    rcases Int.le_total 0 ((gx * xden - x * gw) * RatQ.pow2 k) with hv | hv
    · exact Int.mul_le_mul hle_hi hle_hi hv hB
    · have hv' : 0 ≤ -((gx * xden - x * gw) * RatQ.pow2 k) := by omega
      have hle' : -((gx * xden - x * gw) * RatQ.pow2 k) ≤ (dx : Int) * xden := by omega
      have hm := Int.mul_le_mul hle' hle' hv' hB
      rw [Int.neg_mul_neg] at hm; exact hm
  have hrhs : ((dx : Int) * xden) * ((dx : Int) * xden) = ((dx : Int) * dx) * (xden * xden) := by grind
  omega

/-- Soundness of explicit sharp-radius crossing witness: `G_cross` lies within `rNum / rDen` of `G ∈ B` and activates both vertex `u` and saddle edge `eCross`. -/
theorem checkCrossingWitnessB_sound (pTree : NatTree Plane) (vTree : NatTree Hom3)
    (edges : List EdgeEntry) (u : Nat) (eCross : EdgeEntry) (B : DyadicBox)
    (Gcross : Hom3) (rNum rDen : Int) (hrDen : 0 < rDen)
    (h : checkCrossingWitnessB pTree vTree edges u eCross B Gcross rNum rDen = true) :
    ∃ hpos : Gcross.Pos,
      IsUnstableVertex vTree edges u (Rat3.ofHom Gcross hpos) ∧
      IsSaddleEdge pTree vTree eCross (Rat3.ofHom Gcross hpos) ∧
      ∀ G : Rat3, InBox B G →
        RatQ.lt (Rat3.normSq (Rat3.sub (Rat3.ofHom Gcross hpos) G))
          ⟨rNum * rNum, rDen * rDen, Int.mul_pos hrDen hrDen⟩ := by
  unfold checkCrossingWitnessB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hgw, hdist⟩, hU⟩, hE⟩
  refine ⟨hgw, ?_, ?_, ?_⟩
  · intro e he
    have h1 := List.all_eq_true.mp hU e he
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · simp [heq] at h1
      cases hu : vTree.lookup e.u with
      | none => rw [heq] at hu; simp [hu] at h1
      | some vu =>
        cases hv : vTree.lookup e.v with
        | none => rw [heq] at hu; simp [hu, hv] at h1
        | some vv =>
          rw [heq] at hu; simp [hu, hv] at h1
          exact ⟨vu, vv, rfl, rfl, rowPos_of_hom (epRow vu vv) Gcross hgw h1⟩
    · by_cases h1e : e.u = u
      · simp [h1e] at h1
        cases hu : vTree.lookup e.u with
        | none => rw [h1e] at hu; simp [hu] at h1
        | some vu =>
          cases hv : vTree.lookup e.v with
          | none => rw [h1e] at hu; simp [hu, hv] at h1
          | some vv =>
            have hvv : vu = vv := by rw [h1e, ← heq] at hu; rw [hu] at hv; exact Option.some.inj hv
            rw [h1e] at hu; simp [hu, hv] at h1
            subst hvv
            exact ⟨vu, vu, rfl, rfl, rowPos_of_hom (epRow vu vu) Gcross hgw h1⟩
      · simp [beq_eq_false_iff_ne.mpr h1e, heq] at h1
        cases hu : vTree.lookup e.u with
        | none => simp [hu] at h1
        | some vu =>
          cases hv : vTree.lookup e.v with
          | none => rw [heq] at hv; simp [hu, hv] at h1
          | some vv =>
            rw [heq] at hv; simp [hu, hv] at h1
            exact ⟨vu, vv, rfl, rfl, rowPos_of_hom (epRow vv vu) Gcross hgw h1⟩
  · cases hu : vTree.lookup eCross.u <;> cases hv : vTree.lookup eCross.v <;>
      cases hfi : pTree.lookup eCross.fi <;> cases hfj : pTree.lookup eCross.fj <;>
      simp [hu, hv, hfi, hfj] at hE
    rename_i vu vv pfi pfj
    exact ⟨vu, vv, pfi, pfj, hu, hv, hfi, hfj,
      rowPos_of_hom _ Gcross hgw hE.1.1.1,
      rowPos_of_hom _ Gcross hgw hE.1.1.2,
      rowPos_of_hom _ Gcross hgw hE.1.2,
      rowPos_of_hom _ Gcross hgw hE.2⟩
  · intro G hG
    rcases hG with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
    unfold RatQ.le RatQ.ofDyadic at hx1 hx2 hy1 hy2 hz1 hz2
    dsimp only at hx1 hx2 hy1 hy2 hz1 hz2
    generalize hdx_eq : max (Gcross.x * RatQ.pow2 B.k - B.lx * Gcross.w).natAbs (Gcross.x * RatQ.pow2 B.k - B.ux * Gcross.w).natAbs = dx at hdist
    generalize hdy_eq : max (Gcross.y * RatQ.pow2 B.k - B.ly * Gcross.w).natAbs (Gcross.y * RatQ.pow2 B.k - B.uy * Gcross.w).natAbs = dy at hdist
    generalize hdz_eq : max (Gcross.z * RatQ.pow2 B.k - B.lz * Gcross.w).natAbs (Gcross.z * RatQ.pow2 B.k - B.uz * Gcross.w).natAbs = dz at hdist
    have hcx := coord_diff_sq_le G.x.num Gcross.x Gcross.w B.lx B.ux dx B.k G.x.den G.x.hden hgw hx1 hx2 (hdx_eq ▸ Nat.le_max_left _ _) (hdx_eq ▸ Nat.le_max_right _ _)
    have hcy := coord_diff_sq_le G.y.num Gcross.y Gcross.w B.ly B.uy dy B.k G.y.den G.y.hden hgw hy1 hy2 (hdy_eq ▸ Nat.le_max_left _ _) (hdy_eq ▸ Nat.le_max_right _ _)
    have hcz := coord_diff_sq_le G.z.num Gcross.z Gcross.w B.lz B.uz dz B.k G.z.den G.z.hden hgw hz1 hz2 (hdz_eq ▸ Nat.le_max_left _ _) (hdz_eq ▸ Nat.le_max_right _ _)
    unfold RatQ.lt Rat3.normSq Rat3.sub Rat3.ofHom RatQ.add RatQ.sub RatQ.neg RatQ.mul
    dsimp only
    have hs2 : 0 < RatQ.pow2 B.k * RatQ.pow2 B.k := Int.mul_pos (RatQ.pow2_pos B.k) (RatQ.pow2_pos B.k)
    have hx2p : 0 < G.x.den * G.x.den := Int.mul_pos G.x.hden G.x.hden
    have hy2p : 0 < G.y.den * G.y.den := Int.mul_pos G.y.hden G.y.hden
    have hz2p : 0 < G.z.den * G.z.den := Int.mul_pos G.z.hden G.z.hden
    have hr2 : 0 < rDen * rDen := Int.mul_pos hrDen hrDen
    have hgw2 : 0 < Gcross.w * Gcross.w := Int.mul_pos hgw hgw
    have hD : 0 < (G.x.den * G.x.den) * (G.y.den * G.y.den) * (G.z.den * G.z.den) :=
      Int.mul_pos (Int.mul_pos hx2p hy2p) hz2p
    have hmx := Int.mul_le_mul_of_nonneg_right hcx (Int.le_of_lt (Int.mul_pos (Int.mul_pos hy2p hz2p) hr2))
    have hmy := Int.mul_le_mul_of_nonneg_right hcy (Int.le_of_lt (Int.mul_pos (Int.mul_pos hx2p hz2p) hr2))
    have hmz := Int.mul_le_mul_of_nonneg_right hcz (Int.le_of_lt (Int.mul_pos (Int.mul_pos hx2p hy2p) hr2))
    have hdist' := Int.mul_lt_mul_of_pos_right hdist hD
    let LHS := ((Gcross.x * G.x.den + -G.x.num * Gcross.w) * (Gcross.x * G.x.den + -G.x.num * Gcross.w) *
          (Gcross.w * G.y.den * (Gcross.w * G.y.den)) +
        (Gcross.y * G.y.den + -G.y.num * Gcross.w) * (Gcross.y * G.y.den + -G.y.num * Gcross.w) *
          (Gcross.w * G.x.den * (Gcross.w * G.x.den))) *
        (Gcross.w * G.z.den * (Gcross.w * G.z.den)) +
      (Gcross.z * G.z.den + -G.z.num * Gcross.w) * (Gcross.z * G.z.den + -G.z.num * Gcross.w) *
        (Gcross.w * G.x.den * (Gcross.w * G.x.den) * (Gcross.w * G.y.den * (Gcross.w * G.y.den)))
    let DEN := Gcross.w * G.x.den * (Gcross.w * G.x.den) * (Gcross.w * G.y.den * (Gcross.w * G.y.den)) *
      (Gcross.w * G.z.den * (Gcross.w * G.z.den))
    have hLHS_s : LHS * (rDen * rDen) * (RatQ.pow2 B.k * RatQ.pow2 B.k) ≤
        (((dx : Int) * dx + (dy : Int) * dy + (dz : Int) * dz) * (rDen * rDen) *
          ((G.x.den * G.x.den) * (G.y.den * G.y.den) * (G.z.den * G.z.den))) * (Gcross.w * Gcross.w * (Gcross.w * Gcross.w)) := by
      have e1 : LHS * (rDen * rDen) * (RatQ.pow2 B.k * RatQ.pow2 B.k) =
          (((Gcross.x * G.x.den - G.x.num * Gcross.w) * RatQ.pow2 B.k) * ((Gcross.x * G.x.den - G.x.num * Gcross.w) * RatQ.pow2 B.k) *
              (G.y.den * G.y.den * (G.z.den * G.z.den) * (rDen * rDen)) +
           ((Gcross.y * G.y.den - G.y.num * Gcross.w) * RatQ.pow2 B.k) * ((Gcross.y * G.y.den - G.y.num * Gcross.w) * RatQ.pow2 B.k) *
              (G.x.den * G.x.den * (G.z.den * G.z.den) * (rDen * rDen)) +
           ((Gcross.z * G.z.den - G.z.num * Gcross.w) * RatQ.pow2 B.k) * ((Gcross.z * G.z.den - G.z.num * Gcross.w) * RatQ.pow2 B.k) *
              (G.x.den * G.x.den * (G.y.den * G.y.den) * (rDen * rDen))) *
          (Gcross.w * Gcross.w * (Gcross.w * Gcross.w)) := by dsimp only [LHS]; grind
      have e2 : (((dx : Int) * dx) * (G.x.den * G.x.den) * (G.y.den * G.y.den * (G.z.den * G.z.den) * (rDen * rDen)) +
                 ((dy : Int) * dy) * (G.y.den * G.y.den) * (G.x.den * G.x.den * (G.z.den * G.z.den) * (rDen * rDen)) +
                 ((dz : Int) * dz) * (G.z.den * G.z.den) * (G.x.den * G.x.den * (G.y.den * G.y.den) * (rDen * rDen))) =
          ((dx : Int) * dx + (dy : Int) * dy + (dz : Int) * dz) * (rDen * rDen) *
            ((G.x.den * G.x.den) * (G.y.den * G.y.den) * (G.z.den * G.z.den)) := by grind
      rw [e1, ← e2]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (Int.mul_pos hgw2 hgw2))
    have hRHS_s : (((dx : Int) * dx + (dy : Int) * dy + (dz : Int) * dz) * (rDen * rDen) *
          ((G.x.den * G.x.den) * (G.y.den * G.y.den) * (G.z.den * G.z.den))) * (Gcross.w * Gcross.w * (Gcross.w * Gcross.w)) <
        (rNum * rNum * DEN) * (RatQ.pow2 B.k * RatQ.pow2 B.k) := by
      have hm := Int.mul_lt_mul_of_pos_right hdist' (Int.mul_pos hgw2 hgw2)
      have e1 : (rNum * rNum) * (Gcross.w * Gcross.w) * (RatQ.pow2 B.k * RatQ.pow2 B.k) *
          ((G.x.den * G.x.den) * (G.y.den * G.y.den) * (G.z.den * G.z.den)) *
          (Gcross.w * Gcross.w * (Gcross.w * Gcross.w)) = (rNum * rNum * DEN) * (RatQ.pow2 B.k * RatQ.pow2 B.k) := by
        dsimp only [DEN]; grind
      omega
    have hlt_s : LHS * (rDen * rDen) * (RatQ.pow2 B.k * RatQ.pow2 B.k) < (rNum * rNum * DEN) * (RatQ.pow2 B.k * RatQ.pow2 B.k) :=
      Int.lt_of_le_of_lt hLHS_s hRHS_s
    by_cases hres : LHS * (rDen * rDen) < rNum * rNum * DEN
    · exact hres
    · have hge : rNum * rNum * DEN ≤ LHS * (rDen * rDen) := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hs2)
      omega

/-- Tree-based `F0`/`V36`/no-saddle edge check over balanced `eTree : NatTree EdgeEntry` (zero deep recursion). -/
def checkOneEdgeF0V36NoSaddleB (pTree : NatTree Plane) (vTree : NatTree Hom3)
    (stableF unstableV : Nat) (B : DyadicBox) (rNum rDen : Int) (e : EdgeEntry) : Bool :=
  match pTree.lookup stableF, vTree.lookup e.u, vTree.lookup e.v, pTree.lookup e.fi, pTree.lookup e.fj with
  | some pS, some vu, some vv, some pfi, some pfj =>
    let okF1 := if e.fi == stableF then checkRowPosMarginB B rNum rDen (coRow pS vu vv) else true
    let okF2 := if e.fj == stableF then checkRowPosMarginB B rNum rDen (coRow pS vv vu) else true
    let okV1 := if e.u == unstableV then checkRowPosMarginB B rNum rDen (epRow vu vv) else true
    let okV2 := if e.v == unstableV then checkRowPosMarginB B rNum rDen (epRow vv vu) else true
    let noSaddle :=
      checkRowNegMarginB B rNum rDen (epRow vu vv) ||
      checkRowNegMarginB B rNum rDen (coRow pfi vu vv) ||
      checkRowNegMarginB B rNum rDen (epRow vv vu) ||
      checkRowNegMarginB B rNum rDen (coRow pfj vv vu)
    okF1 && okF2 && okV1 && okV2 && noSaddle
  | _, _, _, _, _ => false

theorem checkF0V36NoSaddleTree_sound (pTree : NatTree Plane) (vTree : NatTree Hom3)
    (eTree : NatTree EdgeEntry) (stableF unstableV : Nat) (B : DyadicBox)
    (rNum rDen : Int) (hrDen : 0 < rDen) (pS : Plane)
    (hps : pTree.lookup stableF = some pS)
    (hall : eTree.All (fun _ e => checkOneEdgeF0V36NoSaddleB pTree vTree stableF unstableV B rNum rDen e = true)) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen →
      IsStableFace pTree vTree eTree.values stableF G' ∧
      IsUnstableVertex vTree eTree.values unstableV G' ∧
      ∀ e ∈ eTree.values, ¬ IsSaddleEdge pTree vTree e G' := by
  intro G G' hG hball
  refine ⟨⟨pS, hps, fun e he => ?_⟩, fun e he => ?_, fun e he hsad => ?_⟩
  · have h1 := NatTree.mem_values_prop hall he
    unfold checkOneEdgeF0V36NoSaddleB at h1
    cases hu : vTree.lookup e.u <;> cases hv : vTree.lookup e.v <;>
      cases hfi : pTree.lookup e.fi <;> cases hfj : pTree.lookup e.fj <;>
      simp [hps, hu, hv, hfi, hfj] at h1
    rename_i vu vv pfi pfj
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hok := h1.1.1.1.1; simp [heq] at hok
      exact ⟨vu, vv, rfl, rfl, checkRowPosMarginB_sound B rNum rDen hrDen _ hok G G' hG hball⟩
    · have hok := h1.1.1.1.2; simp [heq] at hok
      exact ⟨vu, vv, rfl, rfl, checkRowPosMarginB_sound B rNum rDen hrDen _ hok G G' hG hball⟩
  · have h1 := NatTree.mem_values_prop hall he
    unfold checkOneEdgeF0V36NoSaddleB at h1
    cases hu : vTree.lookup e.u <;> cases hv : vTree.lookup e.v <;>
      cases hfi : pTree.lookup e.fi <;> cases hfj : pTree.lookup e.fj <;>
      simp [hps, hu, hv, hfi, hfj] at h1
    rename_i vu vv pfi pfj
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hok := h1.1.1.2; simp [heq] at hok
      exact ⟨vu, vv, rfl, rfl, checkRowPosMarginB_sound B rNum rDen hrDen _ hok G G' hG hball⟩
    · have hok := h1.1.2; simp [heq] at hok
      exact ⟨vu, vv, rfl, rfl, checkRowPosMarginB_sound B rNum rDen hrDen _ hok G G' hG hball⟩
  · have h1 := NatTree.mem_values_prop hall he
    unfold checkOneEdgeF0V36NoSaddleB at h1
    rcases hsad with ⟨vu, vv, pfi, pfj, hu, hv, hfi, hfj, r1, r2, r3, r4⟩
    simp [hps, hu, hv, hfi, hfj] at h1
    rcases h1.2 with ((hc | hc) | hc) | hc
    · exact checkRowNegMarginB_sound B rNum rDen hrDen _ hc G G' hG hball r1
    · exact checkRowNegMarginB_sound B rNum rDen hrDen _ hc G G' hG hball r2
    · exact checkRowNegMarginB_sound B rNum rDen hrDen _ hc G G' hG hball r3
    · exact checkRowNegMarginB_sound B rNum rDen hrDen _ hc G G' hG hball r4

/-- Fast `O(F log E)` face-rejection check using a witness-edge index tree `faceWits : NatTree Nat`. -/
def checkOneFaceWitB (pTree : NatTree Plane) (vTree : NatTree Hom3) (eTree : NatTree EdgeEntry)
    (faceWits : NatTree Nat) (stableF : Nat) (B : DyadicBox) (rNum rDen : Int) (fi : Nat) : Bool :=
  if fi == stableF then true
  else
    match pTree.lookup fi, faceWits.lookup fi with
    | some pf, some eIdx =>
      match eTree.lookup eIdx with
      | some e =>
        match vTree.lookup e.u, vTree.lookup e.v with
        | some vu, some vv =>
          if e.fi == fi then checkRowNegMarginB B rNum rDen (coRow pf vu vv)
          else if e.fj == fi then checkRowNegMarginB B rNum rDen (coRow pf vv vu)
          else false
        | _, _ => false
      | none => false
    | _, _ => false

theorem checkOneFaceWitB_sound (pTree : NatTree Plane) (vTree : NatTree Hom3)
    (eTree : NatTree EdgeEntry) (faceWits : NatTree Nat) (stableF : Nat) (B : DyadicBox)
    (rNum rDen : Int) (hrDen : 0 < rDen) (fi : Nat) (hne : fi ≠ stableF)
    (h : checkOneFaceWitB pTree vTree eTree faceWits stableF B rNum rDen fi = true) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen →
      ¬ IsStableFace pTree vTree eTree.values fi G' := by
  intro G G' hG hball hstab
  unfold checkOneFaceWitB at h
  simp [beq_eq_false_iff_ne.mpr hne] at h
  rcases hstab with ⟨pf, hpf, hedges⟩
  rw [hpf] at h
  cases hw : faceWits.lookup fi with
  | none => rw [hw] at h; cases h
  | some eIdx =>
    rw [hw] at h; dsimp only at h
    cases he : eTree.lookup eIdx with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h; dsimp only at h
      have hmem : e ∈ eTree.values := NatTree.lookup_mem_values he
      cases hu : vTree.lookup e.u <;> cases hv : vTree.lookup e.v <;> simp [hu, hv] at h
      rename_i vu vv
      by_cases h1e : e.fi = fi
      · simp [h1e] at h
        rcases (hedges e hmem).1 h1e with ⟨vu', vv', hu', hv', hpos⟩
        rw [hu] at hu'; rw [hv] at hv'
        cases Option.some.inj hu'; cases Option.some.inj hv'
        exact checkRowNegMarginB_sound B rNum rDen hrDen _ h G G' hG hball hpos
      · simp [h1e] at h
        rcases (hedges e hmem).2 h.1 with ⟨vu', vv', hu', hv', hpos⟩
        rw [hu] at hu'; rw [hv] at hv'
        cases Option.some.inj hu'; cases Option.some.inj hv'
        exact checkRowNegMarginB_sound B rNum rDen hrDen _ h.2 G G' hG hball hpos

/-- Fast `O(V log E)` vertex-rejection check using a witness-edge index tree `vertWits : NatTree Nat`. -/
def checkOneVertWitB (vTree : NatTree Hom3) (eTree : NatTree EdgeEntry)
    (vertWits : NatTree Nat) (unstableV : Nat) (B : DyadicBox) (rNum rDen : Int) (u : Nat) : Bool :=
  if u == unstableV then true
  else
    match vertWits.lookup u with
    | some eIdx =>
      match eTree.lookup eIdx with
      | some e =>
        match vTree.lookup e.u, vTree.lookup e.v with
        | some vu, some vv =>
          if e.u == u then checkRowNegMarginB B rNum rDen (epRow vu vv)
          else if e.v == u then checkRowNegMarginB B rNum rDen (epRow vv vu)
          else false
        | _, _ => false
      | none => false
    | none => false

theorem checkOneVertWitB_sound (vTree : NatTree Hom3) (eTree : NatTree EdgeEntry)
    (vertWits : NatTree Nat) (unstableV : Nat) (B : DyadicBox)
    (rNum rDen : Int) (hrDen : 0 < rDen) (u : Nat) (hne : u ≠ unstableV)
    (h : checkOneVertWitB vTree eTree vertWits unstableV B rNum rDen u = true) :
    ∀ G G' : Rat3, InBox B G → InBallAround G G' rNum rDen hrDen →
      ¬ IsUnstableVertex vTree eTree.values u G' := by
  intro G G' hG hball hunst
  unfold checkOneVertWitB at h
  simp [beq_eq_false_iff_ne.mpr hne] at h
  cases hw : vertWits.lookup u with
  | none => rw [hw] at h; cases h
  | some eIdx =>
    rw [hw] at h; dsimp only at h
    cases he : eTree.lookup eIdx with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h; dsimp only at h
      have hmem : e ∈ eTree.values := NatTree.lookup_mem_values he
      cases hu : vTree.lookup e.u <;> cases hv : vTree.lookup e.v <;> simp [hu, hv] at h
      rename_i vu vv
      by_cases h1e : e.u = u
      · simp [h1e] at h
        rcases (hunst e hmem).1 h1e with ⟨vu', vv', hu', hv', hpos⟩
        rw [hu] at hu'; rw [hv] at hv'
        cases Option.some.inj hu'; cases Option.some.inj hv'
        exact checkRowNegMarginB_sound B rNum rDen hrDen _ h G G' hG hball hpos
      · simp [h1e] at h
        rcases (hunst e hmem).2 h.1 with ⟨vu', vv', hu', hv', hpos⟩
        rw [hu] at hu'; rw [hv] at hv'
        cases Option.some.inj hu'; cases Option.some.inj hv'
        exact checkRowNegMarginB_sound B rNum rDen hrDen _ h.2 G G' hG hball hpos

/-- Tree-based crossing witness check for vertex `u` and saddle edge `eCross` (zero deep recursion). -/
def checkOneEdgeCrossB (vTree : NatTree Hom3) (u : Nat) (Gcross : Hom3) (e : EdgeEntry) : Bool :=
  if e.u == u then
    match vTree.lookup e.u, vTree.lookup e.v with
    | some vu, some vv => decide (0 < Int3.dot (epRow vu vv).1 Gcross.vec + (epRow vu vv).2 * Gcross.w)
    | _, _ => false
  else if e.v == u then
    match vTree.lookup e.u, vTree.lookup e.v with
    | some vu, some vv => decide (0 < Int3.dot (epRow vv vu).1 Gcross.vec + (epRow vv vu).2 * Gcross.w)
    | _, _ => false
  else true

theorem checkCrossingWitnessTree_sound (pTree : NatTree Plane) (vTree : NatTree Hom3)
    (eTree : NatTree EdgeEntry) (u : Nat) (eCross : EdgeEntry) (B : DyadicBox)
    (Gcross : Hom3) (rNum rDen : Int) (hrDen : 0 < rDen)
    (hdist : checkCrossingWitnessB pTree vTree [] u eCross B Gcross rNum rDen = true)
    (hU : eTree.All (fun _ e => checkOneEdgeCrossB vTree u Gcross e = true)) :
    ∃ hpos : Gcross.Pos,
      IsUnstableVertex vTree eTree.values u (Rat3.ofHom Gcross hpos) ∧
      IsSaddleEdge pTree vTree eCross (Rat3.ofHom Gcross hpos) ∧
      ∀ G : Rat3, InBox B G →
        RatQ.lt (Rat3.normSq (Rat3.sub (Rat3.ofHom Gcross hpos) G))
          ⟨rNum * rNum, rDen * rDen, Int.mul_pos hrDen hrDen⟩ := by
  have hbase := checkCrossingWitnessB_sound pTree vTree [] u eCross B Gcross rNum rDen hrDen hdist
  rcases hbase with ⟨hpos, _, hE, hball⟩
  refine ⟨hpos, ?_, hE, hball⟩
  intro e he
  have h1 := NatTree.mem_values_prop hU he
  unfold checkOneEdgeCrossB at h1
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · simp [heq] at h1
    cases hu : vTree.lookup e.u with
    | none => rw [heq] at hu; simp [hu] at h1
    | some vu =>
      cases hv : vTree.lookup e.v with
      | none => rw [heq] at hu; simp [hu, hv] at h1
      | some vv =>
        rw [heq] at hu; simp [hu, hv] at h1
        exact ⟨vu, vv, rfl, rfl, rowPos_of_hom (epRow vu vv) Gcross hpos h1⟩
  · by_cases h1e : e.u = u
    · simp [h1e] at h1
      cases hu : vTree.lookup e.u with
      | none => rw [h1e] at hu; simp [hu] at h1
      | some vu =>
        cases hv : vTree.lookup e.v with
        | none => rw [h1e] at hu; simp [hu, hv] at h1
        | some vv =>
          have hvv : vu = vv := by rw [h1e, ← heq] at hu; rw [hu] at hv; exact Option.some.inj hv
          rw [h1e] at hu; simp [hu, hv] at h1
          subst hvv
          exact ⟨vu, vu, rfl, rfl, rowPos_of_hom (epRow vu vu) Gcross hpos h1⟩
    · simp [beq_eq_false_iff_ne.mpr h1e, heq] at h1
      cases hu : vTree.lookup e.u with
      | none => simp [hu] at h1
      | some vu =>
        cases hv : vTree.lookup e.v with
        | none => rw [heq] at hv; simp [hu, hv] at h1
        | some vv =>
          rw [heq] at hv; simp [hu, hv] at h1
          exact ⟨vu, vv, rfl, rfl, rowPos_of_hom (epRow vv vu) Gcross hpos h1⟩

end OneSidedDieCert
