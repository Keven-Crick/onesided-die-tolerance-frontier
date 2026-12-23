-- Copyright 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
/-!
# Exact 3D Integer and Homogeneous-Rational Vector Geometry (`OneSidedDieCert.Vec3`)

Pure-`Init` foundations for 3D integer vectors (`Int3`), half-space planes (`Plane`),
homogeneous rational points (`Hom3`), dot and cross products, Lagrange's identity,
integer Cauchy–Schwarz, the BAC–CAB vector triple product identity, exact plane
intersection (`planeMeetRaw`), orthogonal projection onto a plane (`projToPlane`),
ball-to-half-space margin soundness, and balanced `NatTree` verified lookup tables.
-/

namespace OneSidedDieCert

/-- Exact 3D integer vector. -/
structure Int3 where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq

/-- Exact integer half-space `n · x ≤ b` (outward normal `n`, offset `b`). -/
structure Plane where
  n : Int3
  b : Int
  deriving Repr, DecidableEq

/-- Homogeneous rational 3D point `(x / w, y / w, z / w)`. -/
structure Hom3 where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving Repr, DecidableEq

namespace Int3

def zero : Int3 := ⟨0, 0, 0⟩

def add (a b : Int3) : Int3 :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

def sub (a b : Int3) : Int3 :=
  ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

def neg (a : Int3) : Int3 :=
  ⟨-a.x, -a.y, -a.z⟩

def smul (c : Int) (a : Int3) : Int3 :=
  ⟨c * a.x, c * a.y, c * a.z⟩

def dot (a b : Int3) : Int :=
  a.x * b.x + a.y * b.y + a.z * b.z

def cross (a b : Int3) : Int3 :=
  ⟨a.y * b.z - a.z * b.y,
   a.z * b.x - a.x * b.z,
   a.x * b.y - a.y * b.x⟩

def normSq (a : Int3) : Int :=
  dot a a

theorem dot_comm (a b : Int3) : dot a b = dot b a := by
  simp only [dot, Int.mul_comm]

theorem dot_add_left (a b c : Int3) : dot (add a b) c = dot a c + dot b c := by
  simp only [dot, add]; grind

theorem dot_add_right (a b c : Int3) : dot a (add b c) = dot a b + dot a c := by
  simp only [dot, add]; grind

theorem dot_sub_left (a b c : Int3) : dot (sub a b) c = dot a c - dot b c := by
  simp only [dot, sub]; grind

theorem dot_sub_right (a b c : Int3) : dot a (sub b c) = dot a b - dot a c := by
  simp only [dot, sub]; grind

theorem dot_neg_left (a b : Int3) : dot (neg a) b = -dot a b := by
  simp only [dot, neg]; grind

theorem dot_neg_right (a b : Int3) : dot a (neg b) = -dot a b := by
  simp only [dot, neg]; grind

theorem dot_smul_left (c : Int) (a b : Int3) : dot (smul c a) b = c * dot a b := by
  simp only [dot, smul]; grind

theorem dot_smul_right (c : Int) (a b : Int3) : dot a (smul c b) = c * dot a b := by
  simp only [dot, smul]; grind

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -t := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-t) * (-t) := Int.mul_nonneg h' h'
    simpa [Int.neg_mul_neg] using hmul

private theorem sq_eq_zero_iff (t : Int) : t * t = 0 ↔ t = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact h1
    · exact h2
  · intro h; simp [h]

theorem normSq_nonneg (a : Int3) : 0 ≤ normSq a := by
  have hx := sq_nonneg a.x
  have hy := sq_nonneg a.y
  have hz := sq_nonneg a.z
  simp only [normSq, dot]
  omega

theorem normSq_eq_zero_iff (a : Int3) : normSq a = 0 ↔ a = zero := by
  cases a with | mk x y z =>
  simp only [normSq, dot, zero, Int3.mk.injEq]
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  constructor
  · intro h
    have hx0 : x * x = 0 := by omega
    have hy0 : y * y = 0 := by omega
    have hz0 : z * z = 0 := by omega
    exact ⟨(sq_eq_zero_iff x).mp hx0, (sq_eq_zero_iff y).mp hy0, (sq_eq_zero_iff z).mp hz0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

theorem normSq_neg (a : Int3) : normSq (neg a) = normSq a := by
  simp only [normSq, dot, neg, Int.neg_mul_neg]

theorem normSq_smul (c : Int) (a : Int3) : normSq (smul c a) = (c * c) * normSq a := by
  simp only [normSq, dot, smul]; grind

theorem cross_anticomm (a b : Int3) : cross a b = neg (cross b a) := by
  cases a; cases b
  simp only [cross, neg, Int3.mk.injEq]; grind

theorem cross_self (a : Int3) : cross a a = zero := by
  cases a
  simp only [cross, zero, Int3.mk.injEq]; grind

theorem dot_cross_left (a b : Int3) : dot a (cross a b) = 0 := by
  cases a; cases b; simp only [dot, cross]; grind

theorem dot_cross_right (a b : Int3) : dot b (cross a b) = 0 := by
  cases a; cases b; simp only [dot, cross]; grind

theorem triple_cyclic (a b c : Int3) : dot a (cross b c) = dot b (cross c a) := by
  cases a; cases b; cases c; simp only [dot, cross]; grind

/-- Lagrange's identity in `Z^3`: `‖a × b‖^2 + (a · b)^2 = ‖a‖^2 ‖b‖^2`. -/
theorem lagrange_identity (a b : Int3) :
    normSq (cross a b) + dot a b * dot a b = normSq a * normSq b := by
  cases a; cases b; simp only [normSq, dot, cross]; grind

/-- Integer Cauchy–Schwarz inequality: `(a · b)^2 ≤ (a · a)(b · b)`. -/
theorem cauchy_schwarz (a b : Int3) :
    dot a b * dot a b ≤ normSq a * normSq b := by
  have hL := lagrange_identity a b
  have hN := normSq_nonneg (cross a b)
  omega

/-- Vector triple product (BAC–CAB identity): `a × (b × c) = (a · c) b - (a · b) c`. -/
theorem bac_cab (a b c : Int3) :
    cross a (cross b c) = sub (smul (dot a c) b) (smul (dot a b) c) := by
  cases a; cases b; cases c
  simp only [cross, sub, smul, dot, Int3.mk.injEq]; grind

/-- Specialized BAC–CAB: `a × (a × b) = (a · b) a - (a · a) b`. -/
theorem bac_cab_self (a b : Int3) :
    cross a (cross a b) = sub (smul (dot a b) a) (smul (normSq a) b) := by
  simpa [normSq] using bac_cab a a b

theorem le_of_sq_le_sq {x B : Int} (hB : 0 ≤ B) (h : x * x ≤ B * B) : x ≤ B := by
  rcases Int.le_total x B with hle | hgt
  · exact hle
  · rcases Int.lt_or_eq_of_le hgt with hlt | heq
    · have h1 : B * B ≤ B * x := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hB
      have h2 : B * x < x * x := Int.mul_lt_mul_of_pos_right hlt (Int.lt_of_le_of_lt hB hlt)
      omega
    · omega

theorem abs_lt_of_sq_lt_sq {x B : Int} (hB : 0 < B) (h : x * x < B * B) : -B < x ∧ x < B := by
  constructor
  · by_cases hx : -B < x
    · exact hx
    · have hle : B ≤ -x := by omega
      have hmul : B * B ≤ (-x) * (-x) := Int.mul_le_mul hle hle (Int.le_of_lt hB) (by omega)
      rw [Int.neg_mul_neg] at hmul
      omega
  · by_cases hx : x < B
    · exact hx
    · have hle : B ≤ x := by omega
      have hmul : B * B ≤ x * x := Int.mul_le_mul hle hle (Int.le_of_lt hB) (by omega)
      omega

/-- Triangle inequality in squared form over `Int3`. -/
theorem normSq_add_le {u v : Int3} {A B : Int}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : normSq u ≤ A * A) (hv : normSq v ≤ B * B) :
    normSq (add u v) ≤ (A + B) * (A + B) := by
  have hcs := cauchy_schwarz u v
  have hprod : normSq u * normSq v ≤ (A * A) * (B * B) :=
    Int.mul_le_mul hu hv (normSq_nonneg v) (Int.mul_nonneg hA hA)
  have hsq : dot u v * dot u v ≤ (A * B) * (A * B) := by
    have heq : (A * B) * (A * B) = (A * A) * (B * B) := by grind
    rw [heq]; exact Int.le_trans hcs hprod
  have hdot : dot u v ≤ A * B := le_of_sq_le_sq (Int.mul_nonneg hA hB) hsq
  have hexp : normSq (add u v) = normSq u + 2 * dot u v + normSq v := by
    cases u; cases v; simp only [normSq, dot, add]; grind
  have hrhs : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by grind
  omega

end Int3

namespace Hom3

def vec (p : Hom3) : Int3 := ⟨p.x, p.y, p.z⟩

/-- Strictly positive homogeneous weight `w > 0`. -/
def Pos (p : Hom3) : Prop := 0 < p.w

/-- Exact rational equality of two homogeneous points. -/
def eqRat (p q : Hom3) : Prop :=
  p.x * q.w = q.x * p.w ∧ p.y * q.w = q.y * p.w ∧ p.z * q.w = q.z * p.w

/-- Unnormalized integer direction `(a - b) * (a.w * b.w)`. -/
def homDiff (a b : Hom3) : Int3 :=
  ⟨a.x * b.w - b.x * a.w, a.y * b.w - b.y * a.w, a.z * b.w - b.z * a.w⟩

/-- Signed half-space slack `p.b * v.w - p.n · v.vec` (positive strictly inside `p.n · x < p.b`). -/
def planeEval (p : Plane) (v : Hom3) : Int :=
  p.b * v.w - Int3.dot p.n v.vec

/-- Exact triple-plane intersection in homogeneous coordinates (oriented so `w > 0` when `det ≠ 0`). -/
def planeMeetRaw (a b c : Plane) : Hom3 :=
  let ab := Int3.cross a.n b.n
  let det := Int3.dot ab c.n
  let bc := Int3.cross b.n c.n
  let ca := Int3.cross c.n a.n
  let x := bc.x * a.b + ca.x * b.b + ab.x * c.b
  let y := bc.y * a.b + ca.y * b.b + ab.y * c.b
  let z := bc.z * a.b + ca.z * b.b + ab.z * c.b
  if 0 ≤ det then ⟨x, y, z, det⟩ else ⟨-x, -y, -z, -det⟩

/-- Exact orthogonal projection of `G` onto plane `a` in homogeneous coordinates. -/
def projToPlane (a : Plane) (G : Hom3) : Hom3 :=
  let aa := Int3.normSq a.n
  let s := a.b * G.w - Int3.dot a.n G.vec
  let v := Int3.add (Int3.smul aa G.vec) (Int3.smul s a.n)
  ⟨v.x, v.y, v.z, G.w * aa⟩

/-- Closed ball membership `‖v‖ ≤ rNum / rDen` (`rNum ≥ 0`, `rDen > 0`). -/
def inBall (v : Hom3) (rNum rDen : Int) : Prop :=
  Int3.normSq v.vec * (rDen * rDen) ≤ (rNum * rNum) * (v.w * v.w)

/-- Open ball membership `‖v‖ < rNum / rDen`. -/
def inOpenBall (v : Hom3) (rNum rDen : Int) : Prop :=
  Int3.normSq v.vec * (rDen * rDen) < (rNum * rNum) * (v.w * v.w)

theorem eqRat_refl (p : Hom3) : eqRat p p := ⟨rfl, rfl, rfl⟩

theorem eqRat_symm {p q : Hom3} (h : eqRat p q) : eqRat q p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem eqRat_trans {p q r : Hom3} (hq : q.Pos) (h1 : eqRat p q) (h2 : eqRat q r) : eqRat p r := by
  have hqw : q.w ≠ 0 := by unfold Pos at hq; omega
  refine ⟨?_, ?_, ?_⟩
  · apply Int.eq_of_mul_eq_mul_right hqw; grind [h1.1, h2.1]
  · apply Int.eq_of_mul_eq_mul_right hqw; grind [h1.2.1, h2.2.1]
  · apply Int.eq_of_mul_eq_mul_right hqw; grind [h1.2.2, h2.2.2]

private theorem planeEval_eqRat_scaled (p : Plane) {v u : Hom3} (h : eqRat v u) :
    planeEval p v * u.w = planeEval p u * v.w := by
  rcases h with ⟨hx, hy, hz⟩
  simp only [planeEval, Int3.dot, vec]; grind

theorem planeEval_eqRat_zero (p : Plane) {v u : Hom3} (hv : v.Pos) (h : eqRat v u)
    (hz : planeEval p v = 0) : planeEval p u = 0 := by
  have hs := planeEval_eqRat_scaled p h
  rw [hz, Int.zero_mul] at hs
  have hvw : v.w ≠ 0 := by unfold Pos at hv; omega
  rcases Int.mul_eq_zero.mp hs.symm with h0 | h1
  · exact h0
  · exact absurd h1 hvw

theorem planeEval_eqRat_pos (p : Plane) {v u : Hom3} (hv : v.Pos) (hu : u.Pos) (h : eqRat v u)
    (hp : 0 < planeEval p v) : 0 < planeEval p u := by
  have hs := planeEval_eqRat_scaled p h
  have hpos : 0 < planeEval p v * u.w := Int.mul_pos hp hu
  rw [hs] at hpos
  by_cases hpu : 0 < planeEval p u
  · exact hpu
  · have hle : planeEval p u ≤ 0 := by omega
    have hmul : planeEval p u * v.w ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hv)
    omega

private theorem cramer_x (a b c v : Int3) :
    Int3.dot (Int3.cross a b) c * v.x =
      (Int3.cross b c).x * Int3.dot a v +
      (Int3.cross c a).x * Int3.dot b v +
      (Int3.cross a b).x * Int3.dot c v := by
  cases a; cases b; cases c; cases v
  simp only [Int3.dot, Int3.cross]; grind

private theorem cramer_y (a b c v : Int3) :
    Int3.dot (Int3.cross a b) c * v.y =
      (Int3.cross b c).y * Int3.dot a v +
      (Int3.cross c a).y * Int3.dot b v +
      (Int3.cross a b).y * Int3.dot c v := by
  cases a; cases b; cases c; cases v
  simp only [Int3.dot, Int3.cross]; grind

private theorem cramer_z (a b c v : Int3) :
    Int3.dot (Int3.cross a b) c * v.z =
      (Int3.cross b c).z * Int3.dot a v +
      (Int3.cross c a).z * Int3.dot b v +
      (Int3.cross a b).z * Int3.dot c v := by
  cases a; cases b; cases c; cases v
  simp only [Int3.dot, Int3.cross]; grind

/-- `planeMeetRaw` lies on all three planes and has positive homogeneous weight when `det ≠ 0`. -/
theorem planeMeetRaw_on_planes (a b c : Plane) (hdet : Int3.dot (Int3.cross a.n b.n) c.n ≠ 0) :
    let m := planeMeetRaw a b c
    planeEval a m = 0 ∧ planeEval b m = 0 ∧ planeEval c m = 0 ∧ m.Pos := by
  cases a with | mk an ab =>
  cases b with | mk bn bb =>
  cases c with | mk cn cb =>
  cases an; cases bn; cases cn
  dsimp only [planeMeetRaw]
  split
  · rename_i hge
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [planeEval, Int3.dot, Int3.cross, vec]; grind
    · simp only [planeEval, Int3.dot, Int3.cross, vec]; grind
    · simp only [planeEval, Int3.dot, Int3.cross, vec]; grind
    · dsimp only [Pos]; grind
  · rename_i hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [planeEval, Int3.dot, Int3.cross, vec]; grind
    · simp only [planeEval, Int3.dot, Int3.cross, vec]; grind
    · simp only [planeEval, Int3.dot, Int3.cross, vec]; grind
    · dsimp only [Pos]; grind

/-- Any homogeneous point lying on three planes equals `planeMeetRaw` rationally. -/
theorem planeMeet_unique (a b c : Plane) (v : Hom3)
    (ha : planeEval a v = 0) (hb : planeEval b v = 0) (hc : planeEval c v = 0) :
    eqRat v (planeMeetRaw a b c) := by
  have hda : Int3.dot a.n v.vec = a.b * v.w := by unfold planeEval at ha; omega
  have hdb : Int3.dot b.n v.vec = b.b * v.w := by unfold planeEval at hb; omega
  have hdc : Int3.dot c.n v.vec = c.b * v.w := by unfold planeEval at hc; omega
  have hx := cramer_x a.n b.n c.n v.vec
  have hy := cramer_y a.n b.n c.n v.vec
  have hz := cramer_z a.n b.n c.n v.vec
  rw [hda, hdb, hdc] at hx hy hz
  dsimp only [vec] at hx hy hz
  dsimp only [planeMeetRaw, eqRat]
  split
  · exact ⟨by grind, by grind, by grind⟩
  · exact ⟨by grind, by grind, by grind⟩

theorem projToPlane_pos (a : Plane) (G : Hom3) (hG : G.Pos) (ha : 0 < Int3.normSq a.n) :
    (projToPlane a G).Pos :=
  Int.mul_pos hG ha

theorem projToPlane_on_plane (a : Plane) (G : Hom3) :
    planeEval a (projToPlane a G) = 0 := by
  cases a with | mk an ab =>
  cases an; cases G
  simp only [planeEval, projToPlane, Int3.normSq, Int3.dot, Int3.add, Int3.smul, vec]; grind

/-- Exact BAC–CAB formula for evaluating plane `b` at the orthogonal projection of `G` onto plane `a`. -/
theorem planeEval_projToPlane (a b : Plane) (G : Hom3) :
    planeEval b (projToPlane a G) =
      (Int3.normSq a.n * b.b - Int3.dot a.n b.n * a.b) * G.w +
      Int3.dot (Int3.cross a.n (Int3.cross a.n b.n)) G.vec := by
  cases a with | mk an ab =>
  cases b with | mk bn bb =>
  cases an; cases bn; cases G
  simp only [planeEval, projToPlane, Int3.normSq, Int3.dot, Int3.cross, Int3.add, Int3.smul, vec]
  grind

/-- Strict half-space positivity on the closed ball `‖G‖ ≤ 1 / h`. -/
theorem halfSpace_of_ball {h e : Int} {n : Int3}
    (hh : 0 < h) (he : 0 < e) (hmargin : Int3.normSq n < (e * h) * (e * h))
    (G : Hom3) (hG : G.Pos) (hball : Int3.normSq G.vec * (h * h) ≤ G.w * G.w) :
    0 < e * G.w + Int3.dot n G.vec := by
  have hcs := Int3.cauchy_schwarz n G.vec
  have hh2 : 0 < h * h := Int.mul_pos hh hh
  have hgw2 : 0 < G.w * G.w := Int.mul_pos hG hG
  have hnn : 0 ≤ Int3.normSq n := Int3.normSq_nonneg n
  have hstep1 : (Int3.dot n G.vec * Int3.dot n G.vec) * (h * h) ≤
      Int3.normSq n * (Int3.normSq G.vec * (h * h)) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hcs (Int.le_of_lt hh2)
    simpa [Int.mul_assoc] using hmul
  have hstep2 : Int3.normSq n * (Int3.normSq G.vec * (h * h)) ≤ Int3.normSq n * (G.w * G.w) :=
    Int.mul_le_mul_of_nonneg_left hball hnn
  have hstep3 : Int3.normSq n * (G.w * G.w) < ((e * h) * (e * h)) * (G.w * G.w) :=
    Int.mul_lt_mul_of_pos_right hmargin hgw2
  have hstep4 : ((e * h) * (e * h)) * (G.w * G.w) = ((e * G.w) * (e * G.w)) * (h * h) := by grind
  have hstrict : (Int3.dot n G.vec * Int3.dot n G.vec) * (h * h) <
      ((e * G.w) * (e * G.w)) * (h * h) := by
    have h12 := Int.le_trans hstep1 hstep2
    have h13 := Int.lt_of_le_of_lt h12 hstep3
    rw [hstep4] at h13
    exact h13
  have hsq : Int3.dot n G.vec * Int3.dot n G.vec < (e * G.w) * (e * G.w) := by
    by_cases hlt : Int3.dot n G.vec * Int3.dot n G.vec < (e * G.w) * (e * G.w)
    · exact hlt
    · have hge : (e * G.w) * (e * G.w) ≤ Int3.dot n G.vec * Int3.dot n G.vec := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hh2)
      omega
  have habs := Int3.abs_lt_of_sq_lt_sq (Int.mul_pos he hG) hsq
  omega

/-- Non-strict half-space non-negativity on the closed ball `‖G‖ ≤ 1 / h`. -/
theorem halfSpace_of_ball_le {h e : Int} {n : Int3}
    (hh : 0 < h) (he : 0 ≤ e) (hmargin : Int3.normSq n ≤ (e * h) * (e * h))
    (G : Hom3) (hG : G.Pos) (hball : Int3.normSq G.vec * (h * h) ≤ G.w * G.w) :
    0 ≤ e * G.w + Int3.dot n G.vec := by
  have hcs := Int3.cauchy_schwarz n G.vec
  have hh2 : 0 < h * h := Int.mul_pos hh hh
  have hgw2 : 0 ≤ G.w * G.w := Int.le_of_lt (Int.mul_pos hG hG)
  have hnn : 0 ≤ Int3.normSq n := Int3.normSq_nonneg n
  have hstep1 : (Int3.dot n G.vec * Int3.dot n G.vec) * (h * h) ≤
      Int3.normSq n * (Int3.normSq G.vec * (h * h)) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hcs (Int.le_of_lt hh2)
    simpa [Int.mul_assoc] using hmul
  have hstep2 : Int3.normSq n * (Int3.normSq G.vec * (h * h)) ≤ Int3.normSq n * (G.w * G.w) :=
    Int.mul_le_mul_of_nonneg_left hball hnn
  have hstep3 : Int3.normSq n * (G.w * G.w) ≤ ((e * h) * (e * h)) * (G.w * G.w) :=
    Int.mul_le_mul_of_nonneg_right hmargin hgw2
  have hstep4 : ((e * h) * (e * h)) * (G.w * G.w) = ((e * G.w) * (e * G.w)) * (h * h) := by grind
  have hle : (Int3.dot n G.vec * Int3.dot n G.vec) * (h * h) ≤
      ((e * G.w) * (e * G.w)) * (h * h) := by
    have h13 := Int.le_trans (Int.le_trans hstep1 hstep2) hstep3
    rw [hstep4] at h13
    exact h13
  have hsq : (-Int3.dot n G.vec) * (-Int3.dot n G.vec) ≤ (e * G.w) * (e * G.w) := by
    rw [Int.neg_mul_neg]
    by_cases h1 : Int3.dot n G.vec * Int3.dot n G.vec ≤ (e * G.w) * (e * G.w)
    · exact h1
    · have hgt : (e * G.w) * (e * G.w) < Int3.dot n G.vec * Int3.dot n G.vec := by omega
      have hmul := Int.mul_lt_mul_of_pos_right hgt hh2
      omega
  have hbound : -Int3.dot n G.vec ≤ e * G.w :=
    Int3.le_of_sq_le_sq (Int.mul_nonneg he (Int.le_of_lt hG)) hsq
  omega

end Hom3

/-- Balanced binary search tree keyed by `Nat` for `O(log N)` kernel-verified table lookups. -/
inductive NatTree (α : Type) where
  | leaf : NatTree α
  | node : Nat → α → NatTree α → NatTree α → NatTree α
  deriving Repr

namespace NatTree

def lookup {α : Type} : NatTree α → Nat → Option α
  | .leaf, _ => none
  | .node k v l r, q =>
    if q == k then some v
    else if q < k then lookup l q
    else lookup r q

def All {α : Type} (P : Nat → α → Prop) : NatTree α → Prop
  | .leaf => True
  | .node k v l r => P k v ∧ All P l ∧ All P r

def allB {α : Type} (p : Nat → α → Bool) : NatTree α → Bool
  | .leaf => true
  | .node k v l r => p k v && allB p l && allB p r

theorem allB_sound {α : Type} (p : Nat → α → Bool) :
    ∀ t : NatTree α, allB p t = true → All (fun k v => p k v = true) t
  | .leaf, _ => trivial
  | .node k v l r, h => by
    simp only [allB, Bool.and_eq_true] at h
    exact ⟨h.1.1, allB_sound p l h.1.2, allB_sound p r h.2⟩

theorem lookup_prop {α : Type} {P : Nat → α → Prop} :
    ∀ {t : NatTree α} {q : Nat} {v : α}, All P t → lookup t q = some v → P q v
  | .leaf, _, _, _, h => by simp [lookup] at h
  | .node k val l r, q, v, ⟨hkv, hl, hr⟩, h => by
    unfold lookup at h
    split at h
    · rename_i heq
      have hqk : q = k := Nat.eq_of_beq_eq_true heq
      cases h
      subst hqk
      exact hkv
    · split at h
      · exact lookup_prop hl h
      · exact lookup_prop hr h

def size {α : Type} : NatTree α → Nat
  | .leaf => 0
  | .node _ _ l r => 1 + size l + size r

def toList {α : Type} : NatTree α → List (Nat × α)
  | .leaf => []
  | .node k v l r => toList l ++ (k, v) :: toList r

def values {α : Type} (t : NatTree α) : List α :=
  (toList t).map Prod.snd

theorem toList_length {α : Type} : ∀ t : NatTree α, (toList t).length = t.size
  | .leaf => rfl
  | .node _ _ l r => by
    simp only [toList, size, List.length_append, List.length_cons, toList_length l, toList_length r]
    omega

theorem values_length {α : Type} (t : NatTree α) : t.values.length = t.size := by
  simp [values, toList_length]

theorem lookup_mem_toList {α : Type} :
    ∀ {t : NatTree α} {q : Nat} {v : α}, lookup t q = some v → (q, v) ∈ toList t
  | .leaf, _, _, h => by simp [lookup] at h
  | .node k val l r, q, v, h => by
    unfold lookup at h
    simp only [toList, List.mem_append, List.mem_cons]
    split at h
    · rename_i heq
      have hqk : q = k := Nat.eq_of_beq_eq_true heq
      cases h
      subst hqk
      exact Or.inr (Or.inl rfl)
    · split at h
      · exact Or.inl (lookup_mem_toList h)
      · exact Or.inr (Or.inr (lookup_mem_toList h))

theorem lookup_mem_values {α : Type} {t : NatTree α} {q : Nat} {v : α}
    (h : lookup t q = some v) : v ∈ t.values :=
  List.mem_map.mpr ⟨(q, v), lookup_mem_toList h, rfl⟩

theorem mem_toList_prop {α : Type} {P : Nat → α → Prop} :
    ∀ {t : NatTree α}, All P t → ∀ kv ∈ toList t, P kv.1 kv.2
  | .leaf, _, _, h => by simp [toList] at h
  | .node k val l r, ⟨hkv, hl, hr⟩, kv, hmem => by
    simp only [toList, List.mem_append, List.mem_cons] at hmem
    rcases hmem with h1 | rfl | h2
    · exact mem_toList_prop hl kv h1
    · exact hkv
    · exact mem_toList_prop hr kv h2

theorem mem_values_prop {α : Type} {P : α → Prop} {t : NatTree α}
    (hall : All (fun _ v => P v) t) {v : α} (hv : v ∈ t.values) : P v := by
  rcases List.mem_map.mp hv with ⟨kv, hkv, rfl⟩
  exact mem_toList_prop hall kv hkv

end NatTree

end OneSidedDieCert
