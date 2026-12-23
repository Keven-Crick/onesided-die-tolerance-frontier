-- Copyright 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
import OneSidedDieCert.Vec3

/-!
# Convex Polytopes, Interiority, and Dyadic `2^-k` Tetrahedron Enclosures (`OneSidedDieCert.Polytope`)

Pure-`Init` formalization of:
1. Unreduced exact rationals (`RatQ`) and 3D rational points (`Rat3`) avoiding kernel GCD blowup.
2. Half-space polyhedron predicates (`InPoly`, `InPolyInt`), deletion monotonicity, and the
   explicit unit-ball / `B(0, 1/40) ⊂ B(0, 1) ⊆ P` interiority lemma (`b_i^2 ≥ ‖a_i‖^2`).
3. Simple polytope vertex/edge/face support and convexity certificate checkers with soundness proofs.
4. Dyadic `2^-k` (`k = 128`) per-tetrahedron floor/ceil enclosure summation soundness and exact
   homogeneous centroid box derivation.
-/

namespace OneSidedDieCert

/-- Exact rational `num / den` with strictly positive denominator (unreduced for zero-GCD proofs). -/
structure RatQ where
  num : Int
  den : Int
  hden : 0 < den

namespace RatQ

def zero : RatQ := ⟨0, 1, by omega⟩

def ofInt (n : Int) : RatQ := ⟨n, 1, by omega⟩

def pow2 (k : Nat) : Int := (2 : Int) ^ k

theorem pow2_pos (k : Nat) : 0 < pow2 k := by
  induction k with
  | zero => simp [pow2]
  | succ n ih =>
    simp only [pow2] at ih ⊢
    rw [Int.pow_succ]
    omega

def ofDyadic (q : Int) (k : Nat) : RatQ :=
  ⟨q, pow2 k, pow2_pos k⟩

def add (p q : RatQ) : RatQ :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Int.mul_pos p.hden q.hden⟩

def neg (p : RatQ) : RatQ :=
  ⟨-p.num, p.den, p.hden⟩

def sub (p q : RatQ) : RatQ :=
  add p (neg q)

def mul (p q : RatQ) : RatQ :=
  ⟨p.num * q.num, p.den * q.den, Int.mul_pos p.hden q.hden⟩

def smulInt (c : Int) (p : RatQ) : RatQ :=
  ⟨c * p.num, p.den, p.hden⟩

def div (p q : RatQ) (hq : 0 < q.num) : RatQ :=
  ⟨p.num * q.den, p.den * q.num, Int.mul_pos p.hden hq⟩

def le (p q : RatQ) : Prop :=
  p.num * q.den ≤ q.num * p.den

def lt (p q : RatQ) : Prop :=
  p.num * q.den < q.num * p.den

def eq (p q : RatQ) : Prop :=
  p.num * q.den = q.num * p.den

def sum : List RatQ → RatQ
  | [] => zero
  | x :: xs => add x (sum xs)

theorem le_refl (p : RatQ) : le p p := Int.le_refl _

theorem le_of_lt {p q : RatQ} (h : lt p q) : le p q := Int.le_of_lt h

theorem le_trans {p q r : RatQ} (h1 : le p q) (h2 : le q r) : le p r := by
  unfold le at *
  have h1' : (p.num * q.den) * r.den ≤ (q.num * p.den) * r.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt r.hden)
  have h2' : (q.num * r.den) * p.den ≤ (r.num * q.den) * p.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt p.hden)
  have hm : (p.num * r.den) * q.den ≤ (r.num * p.den) * q.den := by
    have e1 : (p.num * r.den) * q.den = (p.num * q.den) * r.den := by grind
    have e2 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by grind
    have e3 : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by grind
    omega
  by_cases h : p.num * r.den ≤ r.num * p.den
  · exact h
  · have hgt : r.num * p.den < p.num * r.den := by omega
    have hmul := Int.mul_lt_mul_of_pos_right hgt q.hden
    omega

theorem lt_of_le_of_lt {p q r : RatQ} (h1 : le p q) (h2 : lt q r) : lt p r := by
  unfold le lt at *
  have h1' : (p.num * q.den) * r.den ≤ (q.num * p.den) * r.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt r.hden)
  have h2' : (q.num * r.den) * p.den < (r.num * q.den) * p.den :=
    Int.mul_lt_mul_of_pos_right h2 p.hden
  have hm : (p.num * r.den) * q.den < (r.num * p.den) * q.den := by
    have e1 : (p.num * r.den) * q.den = (p.num * q.den) * r.den := by grind
    have e2 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by grind
    have e3 : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by grind
    omega
  by_cases h : p.num * r.den < r.num * p.den
  · exact h
  · have hge : r.num * p.den ≤ p.num * r.den := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt q.hden)
    omega

theorem lt_of_lt_of_le {p q r : RatQ} (h1 : lt p q) (h2 : le q r) : lt p r := by
  unfold le lt at *
  have h1' : (p.num * q.den) * r.den < (q.num * p.den) * r.den :=
    Int.mul_lt_mul_of_pos_right h1 r.hden
  have h2' : (q.num * r.den) * p.den ≤ (r.num * q.den) * p.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt p.hden)
  have hm : (p.num * r.den) * q.den < (r.num * p.den) * q.den := by
    have e1 : (p.num * r.den) * q.den = (p.num * q.den) * r.den := by grind
    have e2 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by grind
    have e3 : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by grind
    omega
  by_cases h : p.num * r.den < r.num * p.den
  · exact h
  · have hge : r.num * p.den ≤ p.num * r.den := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt q.hden)
    omega

theorem add_le_add {p1 q1 p2 q2 : RatQ} (h1 : le p1 q1) (h2 : le p2 q2) :
    le (add p1 p2) (add q1 q2) := by
  unfold le add at *
  dsimp only
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos p2.hden q2.hden))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos p1.hden q1.hden))
  have e1 : (p1.num * p2.den + p2.num * p1.den) * (q1.den * q2.den) =
      (p1.num * q1.den) * (p2.den * q2.den) + (p2.num * q2.den) * (p1.den * q1.den) := by grind
  have e2 : (q1.num * q2.den + q2.num * q1.den) * (p1.den * p2.den) =
      (q1.num * p1.den) * (p2.den * q2.den) + (q2.num * p2.den) * (p1.den * q1.den) := by grind
  omega

theorem ofDyadic_add_eq (a b : Int) (k : Nat) :
    eq (add (ofDyadic a k) (ofDyadic b k)) (ofDyadic (a + b) k) := by
  unfold eq add ofDyadic
  dsimp only
  grind

theorem le_of_eq_left {p p' q : RatQ} (heq : eq p p') (h : le p' q) : le p q := by
  have h1 : le p p' := by unfold le eq at *; omega
  exact le_trans h1 h

theorem le_of_eq_right {p q q' : RatQ} (heq : eq q q') (h : le p q') : le p q := by
  have h1 : le q' q := by unfold le eq at *; omega
  exact le_trans h h1

/-- Single-term dyadic `2^-k` enclosure soundness: `q_lo * den ≤ num * 2^k ≤ q_hi * den`. -/
theorem dyadic_enclosure_term (r : RatQ) (k : Nat) (qLo qHi : Int)
    (hlo : qLo * r.den ≤ r.num * pow2 k) (hhi : r.num * pow2 k ≤ qHi * r.den) :
    le (ofDyadic qLo k) r ∧ le r (ofDyadic qHi k) := by
  exact ⟨hlo, hhi⟩

/-- List-summation dyadic `2^-k` enclosure soundness (avoids rational GCD blowup). -/
theorem dyadic_enclosure_sum (k : Nat) :
    ∀ (xs : List (RatQ × Int × Int)),
      (∀ t ∈ xs, t.2.1 * t.1.den ≤ t.1.num * pow2 k ∧ t.1.num * pow2 k ≤ t.2.2 * t.1.den) →
      le (ofDyadic (xs.foldl (fun acc t => acc + t.2.1) 0) k) (sum (xs.map Prod.fst)) ∧
      le (sum (xs.map Prod.fst)) (ofDyadic (xs.foldl (fun acc t => acc + t.2.2) 0) k) := by
  have foldl_shift : ∀ {α : Type} (f : α → Int) (l : List α) (init : Int),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
    intro α f l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + f a), ih (f a)]
      omega
  intro xs
  induction xs with
  | nil =>
    intro _
    simp only [List.foldl_nil, List.map_nil, sum, ofDyadic, zero, le]
    exact ⟨by simp, by simp⟩
  | cons hd tl ih =>
    intro hall
    have hhd := hall hd (List.mem_cons_self ..)
    have htl := ih (fun t ht => hall t (List.mem_cons_of_mem hd ht))
    simp only [List.foldl_cons, Int.zero_add, List.map_cons, sum]
    rw [foldl_shift (fun t => t.2.1) tl hd.2.1, foldl_shift (fun t => t.2.2) tl hd.2.2]
    have h1 := add_le_add (dyadic_enclosure_term hd.1 k hd.2.1 hd.2.2 hhd.1 hhd.2).1 htl.1
    have h2 := add_le_add (dyadic_enclosure_term hd.1 k hd.2.1 hd.2.2 hhd.1 hhd.2).2 htl.2
    exact ⟨le_of_eq_left (ofDyadic_add_eq _ _ k).symm h1,
           le_of_eq_right (ofDyadic_add_eq _ _ k).symm h2⟩

/-- Exact centroid coordinate dyadic box soundness from `2^-128` volume & moment enclosures. -/
theorem centroid_coord_box_of_dyadic
    (vol6 mom24 : RatQ) (vLo vHi mLo mHi gLo gHi : Int) (kM kG : Nat)
    (hvLoPos : 0 < vLo)
    (hvLo : le (ofDyadic vLo kM) vol6) (hvHi : le vol6 (ofDyadic vHi kM))
    (hmLo : le (ofDyadic mLo kM) mom24) (hmHi : le mom24 (ofDyadic mHi kM))
    (hGLo1 : gLo * (4 * vLo) ≤ mLo * pow2 kG)
    (hGLo2 : gLo * (4 * vHi) ≤ mLo * pow2 kG)
    (hGHi1 : mHi * pow2 kG ≤ gHi * (4 * vLo))
    (hGHi2 : mHi * pow2 kG ≤ gHi * (4 * vHi)) :
    let den4 := smulInt 4 vol6
    0 < den4.num ∧
    (∀ hpos : 0 < den4.num,
      le (ofDyadic gLo kG) (div mom24 den4 hpos) ∧
      le (div mom24 den4 hpos) (ofDyadic gHi kG)) := by
  have hvPos : 0 < vol6.num := by
    unfold le ofDyadic at hvLo
    dsimp only at hvLo
    have h1 : 0 < vLo * vol6.den := Int.mul_pos hvLoPos vol6.hden
    have h2 : 0 < vol6.num * pow2 kM := Int.lt_of_lt_of_le h1 hvLo
    have hp := pow2_pos kM
    by_cases h : 0 < vol6.num
    · exact h
    · have hle : vol6.num ≤ 0 := by omega
      have hmul := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hp)
      omega
  have hden4 : 0 < (smulInt 4 vol6).num := by
    dsimp only [smulInt]; omega
  refine ⟨hden4, fun hpos => ?_⟩
  have hpM := pow2_pos kM
  have hpG := pow2_pos kG
  unfold le ofDyadic at hvLo hvHi hmLo hmHi
  unfold le ofDyadic div smulInt
  dsimp only at hvLo hvHi hmLo hmHi ⊢
  constructor
  · -- Goal: gLo * (mom24.den * (4 * vol6.num)) ≤ mom24.num * vol6.den * pow2 kG
    -- Step 1: gLo * (4 * vol6.num * pow2 kM) ≤ mLo * pow2 kG * vol6.den
    have hstep1 : gLo * (4 * vol6.num * pow2 kM) ≤ (mLo * pow2 kG) * vol6.den := by
      rcases Int.le_total 0 gLo with hgn | hgp
      · have h1 := Int.mul_le_mul_of_nonneg_left (show 4 * (vol6.num * pow2 kM) ≤ 4 * (vHi * vol6.den) by omega) hgn
        have h2 := Int.mul_le_mul_of_nonneg_right hGLo2 (Int.le_of_lt vol6.hden)
        have e1 : gLo * (4 * (vol6.num * pow2 kM)) = gLo * (4 * vol6.num * pow2 kM) := by grind
        have e2 : gLo * (4 * (vHi * vol6.den)) = (gLo * (4 * vHi)) * vol6.den := by grind
        omega
      · have hgn' : 0 ≤ -gLo := by omega
        have h1 := Int.mul_le_mul_of_nonneg_left (show 4 * (vLo * vol6.den) ≤ 4 * (vol6.num * pow2 kM) by omega) hgn'
        have h2 := Int.mul_le_mul_of_nonneg_right hGLo1 (Int.le_of_lt vol6.hden)
        have e1 : (-gLo) * (4 * (vLo * vol6.den)) = -((gLo * (4 * vLo)) * vol6.den) := by grind
        have e2 : (-gLo) * (4 * (vol6.num * pow2 kM)) = -(gLo * (4 * vol6.num * pow2 kM)) := by grind
        omega
    -- Step 2: multiply by mom24.den > 0 and combine with hmLo: mLo * mom24.den ≤ mom24.num * pow2 kM
    have hstep2 := Int.mul_le_mul_of_nonneg_right hstep1 (Int.le_of_lt mom24.hden)
    have hmLo' := Int.mul_le_mul_of_nonneg_right hmLo (Int.le_of_lt (Int.mul_pos hpG vol6.hden))
    have hcomb : (gLo * (mom24.den * (4 * vol6.num))) * pow2 kM ≤
        (mom24.num * vol6.den * pow2 kG) * pow2 kM := by
      have e1 : (gLo * (mom24.den * (4 * vol6.num))) * pow2 kM =
          (gLo * (4 * vol6.num * pow2 kM)) * mom24.den := by grind
      have e2 : ((mLo * pow2 kG) * vol6.den) * mom24.den =
          (mLo * mom24.den) * (pow2 kG * vol6.den) := by grind
      have e3 : (mom24.num * pow2 kM) * (pow2 kG * vol6.den) =
          (mom24.num * vol6.den * pow2 kG) * pow2 kM := by grind
      omega
    by_cases hres : gLo * (mom24.den * (4 * vol6.num)) ≤ mom24.num * vol6.den * pow2 kG
    · exact hres
    · have hgt : mom24.num * vol6.den * pow2 kG < gLo * (mom24.den * (4 * vol6.num)) := by omega
      have hmul := Int.mul_lt_mul_of_pos_right hgt hpM
      omega
  · -- Goal: mom24.num * vol6.den * pow2 kG ≤ gHi * (mom24.den * (4 * vol6.num))
    have hstep1 : (mHi * pow2 kG) * vol6.den ≤ gHi * (4 * vol6.num * pow2 kM) := by
      rcases Int.le_total 0 gHi with hgn | hgp
      · have h1 := Int.mul_le_mul_of_nonneg_left (show 4 * (vLo * vol6.den) ≤ 4 * (vol6.num * pow2 kM) by omega) hgn
        have h2 := Int.mul_le_mul_of_nonneg_right hGHi1 (Int.le_of_lt vol6.hden)
        have e1 : gHi * (4 * (vLo * vol6.den)) = (gHi * (4 * vLo)) * vol6.den := by grind
        have e2 : gHi * (4 * (vol6.num * pow2 kM)) = gHi * (4 * vol6.num * pow2 kM) := by grind
        omega
      · have hgn' : 0 ≤ -gHi := by omega
        have h1 := Int.mul_le_mul_of_nonneg_left (show 4 * (vol6.num * pow2 kM) ≤ 4 * (vHi * vol6.den) by omega) hgn'
        have h2 := Int.mul_le_mul_of_nonneg_right hGHi2 (Int.le_of_lt vol6.hden)
        have e1 : (-gHi) * (4 * (vol6.num * pow2 kM)) = -(gHi * (4 * vol6.num * pow2 kM)) := by grind
        have e2 : (-gHi) * (4 * (vHi * vol6.den)) = -((gHi * (4 * vHi)) * vol6.den) := by grind
        omega
    have hstep2 := Int.mul_le_mul_of_nonneg_right hstep1 (Int.le_of_lt mom24.hden)
    have hmHi' := Int.mul_le_mul_of_nonneg_right hmHi (Int.le_of_lt (Int.mul_pos hpG vol6.hden))
    have hcomb : (mom24.num * vol6.den * pow2 kG) * pow2 kM ≤
        (gHi * (mom24.den * (4 * vol6.num))) * pow2 kM := by
      have e1 : (mom24.num * vol6.den * pow2 kG) * pow2 kM =
          (mom24.num * pow2 kM) * (pow2 kG * vol6.den) := by grind
      have e2 : (mHi * mom24.den) * (pow2 kG * vol6.den) =
          ((mHi * pow2 kG) * vol6.den) * mom24.den := by grind
      have e3 : (gHi * (4 * vol6.num * pow2 kM)) * mom24.den =
          (gHi * (mom24.den * (4 * vol6.num))) * pow2 kM := by grind
      omega
    by_cases hres : mom24.num * vol6.den * pow2 kG ≤ gHi * (mom24.den * (4 * vol6.num))
    · exact hres
    · have hgt : gHi * (mom24.den * (4 * vol6.num)) < mom24.num * vol6.den * pow2 kG := by omega
      have hmul := Int.mul_lt_mul_of_pos_right hgt hpM
      omega

end RatQ

/-- Exact 3D rational point `(x, y, z)`. -/
structure Rat3 where
  x : RatQ
  y : RatQ
  z : RatQ

namespace Rat3

def ofHom (p : Hom3) (hp : p.Pos) : Rat3 :=
  ⟨⟨p.x, p.w, hp⟩, ⟨p.y, p.w, hp⟩, ⟨p.z, p.w, hp⟩⟩

/-- Convert any `Rat3` to a `Hom3` with strictly positive common denominator `dx * dy * dz`. -/
def toHom (r : Rat3) : Hom3 :=
  ⟨r.x.num * r.y.den * r.z.den,
   r.y.num * r.x.den * r.z.den,
   r.z.num * r.x.den * r.y.den,
   r.x.den * r.y.den * r.z.den⟩

theorem toHom_pos (r : Rat3) : (toHom r).Pos :=
  Int.mul_pos (Int.mul_pos r.x.hden r.y.hden) r.z.hden

def add (a b : Rat3) : Rat3 :=
  ⟨RatQ.add a.x b.x, RatQ.add a.y b.y, RatQ.add a.z b.z⟩

def sub (a b : Rat3) : Rat3 :=
  ⟨RatQ.sub a.x b.x, RatQ.sub a.y b.y, RatQ.sub a.z b.z⟩

/-- Exact evaluation of integer affine functional `n · r + off`. -/
def affineEval (n : Int3) (off : Int) (r : Rat3) : RatQ :=
  RatQ.add (RatQ.add (RatQ.add (RatQ.smulInt n.x r.x) (RatQ.smulInt n.y r.y))
    (RatQ.smulInt n.z r.z)) (RatQ.ofInt off)

/-- Exact squared Euclidean norm `‖r‖^2`. -/
def normSq (r : Rat3) : RatQ :=
  RatQ.add (RatQ.add (RatQ.mul r.x r.x) (RatQ.mul r.y r.y)) (RatQ.mul r.z r.z)

/-- Exact evaluation of `affineEval` agrees with `Hom3` dot product on `toHom r`. -/
theorem affineEval_toHom (n : Int3) (off : Int) (r : Rat3) :
    let h := toHom r
    RatQ.eq (affineEval n off r) ⟨Int3.dot n h.vec + off * h.w, h.w, toHom_pos r⟩ := by
  unfold RatQ.eq affineEval RatQ.add RatQ.smulInt RatQ.ofInt toHom Int3.dot Hom3.vec
  dsimp only
  grind

end Rat3

/-! ## Half-Space Polyhedra and Interiority `B(0, 1/40) ⊂ B(0, 1) ⊆ P` -/

/-- Closed half-space polyhedron `⋂_{p ∈ planes} {x : p.n · x ≤ p.b}`. -/
def InPoly (planes : List Plane) (x : Hom3) : Prop :=
  x.Pos ∧ ∀ p ∈ planes, 0 ≤ Hom3.planeEval p x

/-- Strict interior of a half-space polyhedron `⋂_{p ∈ planes} {x : p.n · x < p.b}`. -/
def InPolyInt (planes : List Plane) (x : Hom3) : Prop :=
  x.Pos ∧ ∀ p ∈ planes, 0 < Hom3.planeEval p x

/-- Plane contains the closed unit ball `B(0, 1)`: `0 < b ∧ ‖n‖^2 ≤ b^2`. -/
def PlaneUnitBall (p : Plane) : Prop :=
  0 < p.b ∧ Int3.normSq p.n ≤ p.b * p.b

theorem inPoly_mono {sub planes : List Plane} (hsub : ∀ p ∈ sub, p ∈ planes)
    {x : Hom3} (hx : InPoly planes x) : InPoly sub x :=
  ⟨hx.1, fun p hp => hx.2 p (hsub p hp)⟩

theorem inPolyInt_mono {sub planes : List Plane} (hsub : ∀ p ∈ sub, p ∈ planes)
    {x : Hom3} (hx : InPolyInt planes x) : InPolyInt sub x :=
  ⟨hx.1, fun p hp => hx.2 p (hsub p hp)⟩

/-- If every plane satisfies `b_i > 0` and `‖a_i‖^2 ≤ b_i^2`, then `B(0, 1) ⊆ P`. -/
theorem unitBall_subset_poly (planes : List Plane) (hub : ∀ p ∈ planes, PlaneUnitBall p) :
    ∀ x : Hom3, x.Pos → Hom3.inBall x 1 1 → InPoly planes x := by
  intro x hx hball
  refine ⟨hx, fun p hp => ?_⟩
  rcases hub p hp with ⟨hb, hns⟩
  have hball' : Int3.normSq x.vec * (1 * 1) ≤ x.w * x.w := by
    unfold Hom3.inBall at hball; simpa using hball
  have hmargin : Int3.normSq (Int3.neg p.n) ≤ (p.b * 1) * (p.b * 1) := by
    rw [Int3.normSq_neg]; simpa using hns
  have h := Hom3.halfSpace_of_ball_le (h := 1) (e := p.b) (n := Int3.neg p.n)
    (by omega) (Int.le_of_lt hb) hmargin x hx hball'
  rw [Int3.dot_neg_left] at h
  unfold Hom3.planeEval
  omega

/-- If `b_i > 0 ∧ ‖a_i‖^2 ≤ b_i^2` for all planes, then `B(0, 1/h) ⊂ int(P)` for every `h > 1`. -/
theorem ball_inv_h_subset_polyInt (planes : List Plane) (hub : ∀ p ∈ planes, PlaneUnitBall p)
    (h : Int) (hh : 1 < h) :
    ∀ x : Hom3, x.Pos → Hom3.inBall x 1 h → InPolyInt planes x := by
  intro x hx hball
  refine ⟨hx, fun p hp => ?_⟩
  rcases hub p hp with ⟨hb, hns⟩
  have hball' : Int3.normSq x.vec * (h * h) ≤ x.w * x.w := by
    unfold Hom3.inBall at hball; simpa using hball
  have hh2 : 1 < h * h := by
    have h1 : 1 * 1 < h * h := Int.mul_lt_mul hh (Int.le_of_lt hh) (by omega) (by omega)
    omega
  have hb2 : 0 < p.b * p.b := Int.mul_pos hb hb
  have hmargin : Int3.normSq (Int3.neg p.n) < (p.b * h) * (p.b * h) := by
    rw [Int3.normSq_neg]
    have hstrict : p.b * p.b * 1 < p.b * p.b * (h * h) := Int.mul_lt_mul_of_pos_left hh2 hb2
    have heq : (p.b * h) * (p.b * h) = p.b * p.b * (h * h) := by grind
    omega
  have hres := Hom3.halfSpace_of_ball (h := h) (e := p.b) (n := Int3.neg p.n)
    (by omega) hb hmargin x hx hball'
  rw [Int3.dot_neg_left] at hres
  unfold Hom3.planeEval
  omega

/-- Explicit interiority closure: `B(0, 1/40) ⊂ int(P)` whenever every plane satisfies `PlaneUnitBall`. -/
theorem ball_1_40_subset_polyInt (planes : List Plane) (hub : ∀ p ∈ planes, PlaneUnitBall p) :
    ∀ x : Hom3, x.Pos → Hom3.inBall x 1 40 → InPolyInt planes x :=
  ball_inv_h_subset_polyInt planes hub 40 (by omega)

/-! ## Simple Vertex / Edge / Face Polytope Support Certificates -/

/-- Simple vertex record: vertex index, sorted defining plane triple `(p0, p1, p2)`, and point `v`. -/
structure VertEntry where
  idx : Nat
  p0 : Nat
  p1 : Nat
  p2 : Nat
  v : Hom3
  deriving Repr, DecidableEq

/-- Directed edge record `(u, v)` with face `fi` on the CCW left and `fj` on the opposite side. -/
structure EdgeEntry where
  u : Nat
  v : Nat
  fi : Nat
  fj : Nat
  deriving Repr, DecidableEq

/-- Simple vertex support predicate against an indexed plane list. -/
def SimpleVertexCert (planesIdx : List (Nat × Plane)) (ve : VertEntry) : Prop :=
  ve.v.Pos ∧ ve.p0 < ve.p1 ∧ ve.p1 < ve.p2 ∧
    ∀ mp ∈ planesIdx,
      if mp.1 = ve.p0 ∨ mp.1 = ve.p1 ∨ mp.1 = ve.p2 then
        Hom3.planeEval mp.2 ve.v = 0
      else
        0 < Hom3.planeEval mp.2 ve.v

def checkPlaneUnitBallB (p : Plane) : Bool :=
  decide (0 < p.b) && decide (Int3.normSq p.n ≤ p.b * p.b) && decide (0 < Int3.normSq p.n)

theorem checkPlaneUnitBallB_sound (planes : List Plane)
    (h : planes.all checkPlaneUnitBallB = true) :
    ∀ p ∈ planes, PlaneUnitBall p ∧ 0 < Int3.normSq p.n := by
  intro p hp
  have hb := List.all_eq_true.mp h p hp
  simp only [checkPlaneUnitBallB, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨⟨hb.1.1, hb.1.2⟩, hb.2⟩

def checkSimpleVertB (planesIdx : List (Nat × Plane)) (ve : VertEntry) : Bool :=
  decide (0 < ve.v.w) && decide (ve.p0 < ve.p1) && decide (ve.p1 < ve.p2) &&
    planesIdx.all fun mp =>
      if mp.1 == ve.p0 || mp.1 == ve.p1 || mp.1 == ve.p2 then
        Hom3.planeEval mp.2 ve.v == 0
      else
        decide (0 < Hom3.planeEval mp.2 ve.v)

theorem checkSimpleVertB_sound (planesIdx : List (Nat × Plane)) (ve : VertEntry)
    (h : checkSimpleVertB planesIdx ve = true) :
    SimpleVertexCert planesIdx ve := by
  simp only [checkSimpleVertB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hw, h01⟩, h12⟩, hall⟩
  refine ⟨hw, h01, h12, fun mp hmp => ?_⟩
  have h1 := List.all_eq_true.mp hall mp hmp
  by_cases hmem : mp.1 = ve.p0 ∨ mp.1 = ve.p1 ∨ mp.1 = ve.p2
  · simp only [hmem, ↓reduceIte]
    have hcond : (mp.1 == ve.p0 || mp.1 == ve.p1 || mp.1 == ve.p2) = true := by
      rcases hmem with he | he | he <;> simp [he]
    rw [hcond] at h1
    exact beq_iff_eq.mp h1
  · simp only [hmem, ↓reduceIte]
    have hcond : (mp.1 == ve.p0 || mp.1 == ve.p1 || mp.1 == ve.p2) = false := by
      have h0 : mp.1 ≠ ve.p0 := fun e => hmem (Or.inl e)
      have h1' : mp.1 ≠ ve.p1 := fun e => hmem (Or.inr (Or.inl e))
      have h2 : mp.1 ≠ ve.p2 := fun e => hmem (Or.inr (Or.inr e))
      simp [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1', beq_eq_false_iff_ne.mpr h2]
    rw [hcond] at h1
    exact of_decide_eq_true h1

/-- Tree-based simple vertex check against balanced `pTree : NatTree Plane` (depth `O(log F)`, zero deep recursion). -/
def checkSimpleVertTreeB (pTree : NatTree Plane) (ve : VertEntry) : Bool :=
  decide (0 < ve.v.w) && decide (ve.p0 < ve.p1) && decide (ve.p1 < ve.p2) &&
    pTree.allB fun k p =>
      if k == ve.p0 || k == ve.p1 || k == ve.p2 then
        Hom3.planeEval p ve.v == 0
      else
        decide (0 < Hom3.planeEval p ve.v)

theorem checkSimpleVertTreeB_sound (pTree : NatTree Plane) (ve : VertEntry)
    (h : checkSimpleVertTreeB pTree ve = true) :
    SimpleVertexCert pTree.toList ve := by
  simp only [checkSimpleVertTreeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hw, h01⟩, h12⟩, hall⟩
  have hallP := NatTree.allB_sound _ pTree hall
  refine ⟨hw, h01, h12, fun mp hmp => ?_⟩
  have h1 := NatTree.mem_toList_prop hallP mp hmp
  by_cases hmem : mp.1 = ve.p0 ∨ mp.1 = ve.p1 ∨ mp.1 = ve.p2
  · simp only [hmem, ↓reduceIte]
    have hcond : (mp.1 == ve.p0 || mp.1 == ve.p1 || mp.1 == ve.p2) = true := by
      rcases hmem with he | he | he <;> simp [he]
    rw [hcond] at h1
    exact beq_iff_eq.mp h1
  · simp only [hmem, ↓reduceIte]
    have hcond : (mp.1 == ve.p0 || mp.1 == ve.p1 || mp.1 == ve.p2) = false := by
      have h0 : mp.1 ≠ ve.p0 := fun e => hmem (Or.inl e)
      have h1' : mp.1 ≠ ve.p1 := fun e => hmem (Or.inr (Or.inl e))
      have h2 : mp.1 ≠ ve.p2 := fun e => hmem (Or.inr (Or.inr e))
      simp [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1', beq_eq_false_iff_ne.mpr h2]
    rw [hcond] at h1
    exact of_decide_eq_true h1

theorem simpleVert_inPoly (planesIdx : List (Nat × Plane)) (ve : VertEntry)
    (h : SimpleVertexCert planesIdx ve) :
    InPoly (planesIdx.map Prod.snd) ve.v := by
  refine ⟨h.1, fun p hp => ?_⟩
  rcases List.mem_map.mp hp with ⟨mp, hmp, rfl⟩
  have h2 := h.2.2.2 mp hmp
  by_cases hmem : mp.1 = ve.p0 ∨ mp.1 = ve.p1 ∨ mp.1 = ve.p2
  · simp only [hmem, ↓reduceIte] at h2; omega
  · simp only [hmem, ↓reduceIte] at h2; omega

/-! ## Fan-Tetrahedron Exact Volume/Moment Specification & Dyadic `2^-128` Checker -/

/-- One fan tetrahedron `(0, a, b, c)` with certified `2^-128` floor bounds `(vLo, mxLo, myLo, mzLo)`. -/
structure FanTriCert where
  a : Nat
  b : Nat
  c : Nat
  vLo : Int
  mxLo : Int
  myLo : Int
  mzLo : Int
  deriving Repr, DecidableEq

/-- Exact `6 * Vol(0, a, b, c)` as an unreduced `RatQ`. -/
def fanTetVol6 (a b c : Hom3) (ha : a.Pos) (hb : b.Pos) (hc : c.Pos) : RatQ :=
  ⟨Int3.dot a.vec (Int3.cross b.vec c.vec),
   a.w * b.w * c.w,
   Int.mul_pos (Int.mul_pos ha hb) hc⟩

/-- Exact `24 * Moment_x(0, a, b, c)` as an unreduced `RatQ`. -/
def fanTetMom24X (a b c : Hom3) (ha : a.Pos) (hb : b.Pos) (hc : c.Pos) : RatQ :=
  let det := Int3.dot a.vec (Int3.cross b.vec c.vec)
  let denV := a.w * b.w * c.w
  ⟨det * (a.x * b.w * c.w + b.x * a.w * c.w + c.x * a.w * b.w),
   denV * denV,
   Int.mul_pos (Int.mul_pos (Int.mul_pos ha hb) hc) (Int.mul_pos (Int.mul_pos ha hb) hc)⟩

/-- Exact `24 * Moment_y(0, a, b, c)` as an unreduced `RatQ`. -/
def fanTetMom24Y (a b c : Hom3) (ha : a.Pos) (hb : b.Pos) (hc : c.Pos) : RatQ :=
  let det := Int3.dot a.vec (Int3.cross b.vec c.vec)
  let denV := a.w * b.w * c.w
  ⟨det * (a.y * b.w * c.w + b.y * a.w * c.w + c.y * a.w * b.w),
   denV * denV,
   Int.mul_pos (Int.mul_pos (Int.mul_pos ha hb) hc) (Int.mul_pos (Int.mul_pos ha hb) hc)⟩

/-- Exact `24 * Moment_z(0, a, b, c)` as an unreduced `RatQ`. -/
def fanTetMom24Z (a b c : Hom3) (ha : a.Pos) (hb : b.Pos) (hc : c.Pos) : RatQ :=
  let det := Int3.dot a.vec (Int3.cross b.vec c.vec)
  let denV := a.w * b.w * c.w
  ⟨det * (a.z * b.w * c.w + b.z * a.w * c.w + c.z * a.w * b.w),
   denV * denV,
   Int.mul_pos (Int.mul_pos (Int.mul_pos ha hb) hc) (Int.mul_pos (Int.mul_pos ha hb) hc)⟩

/-- `2^128` dyadic scale constant. -/
def scale128 : Int := RatQ.pow2 128

/-- `2^120` centroid box scale constant. -/
def scale120 : Int := RatQ.pow2 120

/-- Check one fan tetrahedron's positive orientation and `2^-128` floor/ceil enclosures. -/
def checkFanTriB (vTree : NatTree Hom3) (t : FanTriCert) : Bool :=
  match vTree.lookup t.a, vTree.lookup t.b, vTree.lookup t.c with
  | some va, some vb, some vc =>
    let det := Int3.dot va.vec (Int3.cross vb.vec vc.vec)
    let denV := va.w * vb.w * vc.w
    let denM := denV * denV
    let numX := det * (va.x * vb.w * vc.w + vb.x * va.w * vc.w + vc.x * va.w * vb.w)
    let numY := det * (va.y * vb.w * vc.w + vb.y * va.w * vc.w + vc.y * va.w * vb.w)
    let numZ := det * (va.z * vb.w * vc.w + vb.z * va.w * vc.w + vc.z * va.w * vb.w)
    decide (0 < det) &&
    decide (t.vLo * denV ≤ det * scale128) && decide (det * scale128 ≤ (t.vLo + 1) * denV) &&
    decide (t.mxLo * denM ≤ numX * scale128) && decide (numX * scale128 ≤ (t.mxLo + 1) * denM) &&
    decide (t.myLo * denM ≤ numY * scale128) && decide (numY * scale128 ≤ (t.myLo + 1) * denM) &&
    decide (t.mzLo * denM ≤ numZ * scale128) && decide (numZ * scale128 ≤ (t.mzLo + 1) * denM)
  | _, _, _ => false

/-- Total exact rational `6*Vol` and `24*Mom` over a fan triangle list (using `zero` for missing lookup). -/
def fanSumVol6 (vTree : NatTree Hom3) (tris : List FanTriCert) : RatQ :=
  RatQ.sum (tris.map fun t =>
    match vTree.lookup t.a, vTree.lookup t.b, vTree.lookup t.c with
    | some va, some vb, some vc =>
      if h : 0 < va.w ∧ 0 < vb.w ∧ 0 < vc.w then
        fanTetVol6 va vb vc h.1 h.2.1 h.2.2
      else RatQ.zero
    | _, _, _ => RatQ.zero)

def fanSumMom24X (vTree : NatTree Hom3) (tris : List FanTriCert) : RatQ :=
  RatQ.sum (tris.map fun t =>
    match vTree.lookup t.a, vTree.lookup t.b, vTree.lookup t.c with
    | some va, some vb, some vc =>
      if h : 0 < va.w ∧ 0 < vb.w ∧ 0 < vc.w then
        fanTetMom24X va vb vc h.1 h.2.1 h.2.2
      else RatQ.zero
    | _, _, _ => RatQ.zero)

def fanSumMom24Y (vTree : NatTree Hom3) (tris : List FanTriCert) : RatQ :=
  RatQ.sum (tris.map fun t =>
    match vTree.lookup t.a, vTree.lookup t.b, vTree.lookup t.c with
    | some va, some vb, some vc =>
      if h : 0 < va.w ∧ 0 < vb.w ∧ 0 < vc.w then
        fanTetMom24Y va vb vc h.1 h.2.1 h.2.2
      else RatQ.zero
    | _, _, _ => RatQ.zero)

def fanSumMom24Z (vTree : NatTree Hom3) (tris : List FanTriCert) : RatQ :=
  RatQ.sum (tris.map fun t =>
    match vTree.lookup t.a, vTree.lookup t.b, vTree.lookup t.c with
    | some va, some vb, some vc =>
      if h : 0 < va.w ∧ 0 < vb.w ∧ 0 < vc.w then
        fanTetMom24Z va vb vc h.1 h.2.1 h.2.2
      else RatQ.zero
    | _, _, _ => RatQ.zero)

/-- Exact dyadic `2^-128` enclosure soundness for all 4 fan-triangulation sums simultaneously. -/
theorem checkFanTris_sound (vTree : NatTree Hom3)
    (hvPos : vTree.All (fun _ v => v.Pos))
    (tris : List FanTriCert)
    (hchk : tris.all (checkFanTriB vTree) = true) :
    let vSumLo := tris.foldl (fun acc t => acc + t.vLo) 0
    let mxSumLo := tris.foldl (fun acc t => acc + t.mxLo) 0
    let mySumLo := tris.foldl (fun acc t => acc + t.myLo) 0
    let mzSumLo := tris.foldl (fun acc t => acc + t.mzLo) 0
    let n : Int := tris.length
    RatQ.le (RatQ.ofDyadic vSumLo 128) (fanSumVol6 vTree tris) ∧
    RatQ.le (fanSumVol6 vTree tris) (RatQ.ofDyadic (vSumLo + n) 128) ∧
    RatQ.le (RatQ.ofDyadic mxSumLo 128) (fanSumMom24X vTree tris) ∧
    RatQ.le (fanSumMom24X vTree tris) (RatQ.ofDyadic (mxSumLo + n) 128) ∧
    RatQ.le (RatQ.ofDyadic mySumLo 128) (fanSumMom24Y vTree tris) ∧
    RatQ.le (fanSumMom24Y vTree tris) (RatQ.ofDyadic (mySumLo + n) 128) ∧
    RatQ.le (RatQ.ofDyadic mzSumLo 128) (fanSumMom24Z vTree tris) ∧
    RatQ.le (fanSumMom24Z vTree tris) (RatQ.ofDyadic (mzSumLo + n) 128) := by
  have foldl_shift : ∀ (f : FanTriCert → Int) (l : List FanTriCert) (init : Int),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
    intro f l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + f a), ih (f a)]
      omega
  induction tris with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Int.ofNat_zero, Int.add_zero,
      fanSumVol6, fanSumMom24X, fanSumMom24Y, fanSumMom24Z, List.map_nil, RatQ.sum,
      RatQ.ofDyadic, RatQ.zero, RatQ.le]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhd, htl⟩
    have ih' := ih htl
    simp only [List.foldl_cons, Int.zero_add, List.length_cons,
      fanSumVol6, fanSumMom24X, fanSumMom24Y, fanSumMom24Z, List.map_cons, RatQ.sum] at ih' ⊢
    rw [foldl_shift (·.vLo) tl hd.vLo, foldl_shift (·.mxLo) tl hd.mxLo,
        foldl_shift (·.myLo) tl hd.myLo, foldl_shift (·.mzLo) tl hd.mzLo]
    unfold checkFanTriB at hhd
    cases hA : vTree.lookup hd.a with
    | none => rw [hA] at hhd; cases hhd
    | some va =>
      cases hB : vTree.lookup hd.b with
      | none => rw [hA, hB] at hhd; cases hhd
      | some vb =>
        cases hC : vTree.lookup hd.c with
        | none => rw [hA, hB, hC] at hhd; cases hhd
        | some vc =>
          rw [hA, hB, hC] at hhd
          have hva : va.Pos := NatTree.lookup_prop hvPos hA
          have hvb : vb.Pos := NatTree.lookup_prop hvPos hB
          have hvc : vc.Pos := NatTree.lookup_prop hvPos hC
          have hw3 : 0 < va.w ∧ 0 < vb.w ∧ 0 < vc.w := ⟨hva, hvb, hvc⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhd
          rcases hhd with ⟨⟨⟨⟨⟨⟨⟨⟨_, hv1⟩, hv2⟩, hx1⟩, hx2⟩, hy1⟩, hy2⟩, hz1⟩, hz2⟩
          dsimp only
          simp only [hw3]
          have hvEnc := RatQ.dyadic_enclosure_term (fanTetVol6 va vb vc hva hvb hvc) 128 hd.vLo (hd.vLo + 1) hv1 hv2
          have hxEnc := RatQ.dyadic_enclosure_term (fanTetMom24X va vb vc hva hvb hvc) 128 hd.mxLo (hd.mxLo + 1) hx1 hx2
          have hyEnc := RatQ.dyadic_enclosure_term (fanTetMom24Y va vb vc hva hvb hvc) 128 hd.myLo (hd.myLo + 1) hy1 hy2
          have hzEnc := RatQ.dyadic_enclosure_term (fanTetMom24Z va vb vc hva hvb hvc) 128 hd.mzLo (hd.mzLo + 1) hz1 hz2
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact RatQ.le_of_eq_left (RatQ.ofDyadic_add_eq _ _ 128).symm (RatQ.add_le_add hvEnc.1 ih'.1)
          · have hhi := RatQ.le_of_eq_right (RatQ.ofDyadic_add_eq (hd.vLo + 1) _ 128).symm (RatQ.add_le_add hvEnc.2 ih'.2.1)
            have heq : (hd.vLo + 1) + (tl.foldl (fun acc t => acc + t.vLo) 0 + ↑tl.length) =
                hd.vLo + tl.foldl (fun acc t => acc + t.vLo) 0 + ↑(tl.length + 1) := by omega
            rwa [heq] at hhi
          · exact RatQ.le_of_eq_left (RatQ.ofDyadic_add_eq _ _ 128).symm (RatQ.add_le_add hxEnc.1 ih'.2.2.1)
          · have hhi := RatQ.le_of_eq_right (RatQ.ofDyadic_add_eq (hd.mxLo + 1) _ 128).symm (RatQ.add_le_add hxEnc.2 ih'.2.2.2.1)
            have heq : (hd.mxLo + 1) + (tl.foldl (fun acc t => acc + t.mxLo) 0 + ↑tl.length) =
                hd.mxLo + tl.foldl (fun acc t => acc + t.mxLo) 0 + ↑(tl.length + 1) := by omega
            rwa [heq] at hhi
          · exact RatQ.le_of_eq_left (RatQ.ofDyadic_add_eq _ _ 128).symm (RatQ.add_le_add hyEnc.1 ih'.2.2.2.2.1)
          · have hhi := RatQ.le_of_eq_right (RatQ.ofDyadic_add_eq (hd.myLo + 1) _ 128).symm (RatQ.add_le_add hyEnc.2 ih'.2.2.2.2.2.1)
            have heq : (hd.myLo + 1) + (tl.foldl (fun acc t => acc + t.myLo) 0 + ↑tl.length) =
                hd.myLo + tl.foldl (fun acc t => acc + t.myLo) 0 + ↑(tl.length + 1) := by omega
            rwa [heq] at hhi
          · exact RatQ.le_of_eq_left (RatQ.ofDyadic_add_eq _ _ 128).symm (RatQ.add_le_add hzEnc.1 ih'.2.2.2.2.2.2.1)
          · have hhi := RatQ.le_of_eq_right (RatQ.ofDyadic_add_eq (hd.mzLo + 1) _ 128).symm (RatQ.add_le_add hzEnc.2 ih'.2.2.2.2.2.2.2)
            have heq : (hd.mzLo + 1) + (tl.foldl (fun acc t => acc + t.mzLo) 0 + ↑tl.length) =
                hd.mzLo + tl.foldl (fun acc t => acc + t.mzLo) 0 + ↑(tl.length + 1) := by omega
            rwa [heq] at hhi

end OneSidedDieCert
