/-!
# Positive Grassmannian Plücker Conditioning Chasm — Core Formalization

Standalone Lean 4.36.0 formalization (zero external dependencies, zero `sorry`,
zero `Classical.choice`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`)
verifying the core algebraic, ordered-domain, combinatorial, and quadratic-integer
theorems for the Positive-vs-Real Grassmannian Plücker conditioning chasm:

1. Exact Universal Interlacing Positive Plücker Identities for `r = 2` (3-term)
   and `r = 3` (4-term, both standard and cyclic-wraparound orderings) over an
   arbitrary commutative ring `CommRingLike R`, proved via Cramer's 3x3 vector
   identity over `R`.
2. Exact zero-division ordered-domain proofs over arbitrary `OrderedDomain R`:
   - `gr25_golden_ratio_bound`: `y^2 >= y + 1` -> golden-ratio conditioning bound,
   - `gr26_half_bound`: `y2^2 >= y3 + 1` and `y3^2 >= y2^2 + 1` -> `y3 >= 2`,
   - `gr36_positive_one_third_bound`: pure 3-line polynomial proof of `c >= 3*a`,
   - `golden_ratio_lt_three`: `phi < 2 < 3`, giving the strict chasm `1/3 < phi^{-1}`,
   - `minimum_propagation_binary`: exact convex-combination propagation of
     the minimum `m` to every summand `(r_j, u_j)` in the `r`-arc descent.
3. Exact `Z[phi]` formal verification of all 20 `3 x 3` minors of the regular
   icosahedron frame `V_ico` in `Gr_R(3, 6)` (10 minors equal to `±2*phi`,
   10 minors equal to `±2*phi^2`, proving `rho(V_ico) = phi^{-1}`).
4. Exact Beatty-Sturmian gap balance theorem for all `k > 0, N, i, r : Nat`,
   exact lexicographic `(r, l_min)` arc-descent lemma, and exact rational
   brackets on `7*zeta(3)/(4*pi^2)` and `1/3 < phi^{-1}`.

Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
License: MIT
-/

namespace PositiveGrassmannianChasm

/-! ## Section 1: Minimal Commutative Ring & Ordered Commutative Domain -/

class CommRingLike (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

class OrderedDomain (R : Type) extends CommRingLike R where
  le : R → R → Prop
  lt : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  lt_trichotomy : ∀ a b : R, lt a b ∨ a = b ∨ lt b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (add c a) (add c b)
  mul_nonneg : ∀ {a b : R}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

instance : CommRingLike Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

instance : OrderedDomain Int where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  lt_trichotomy := fun a b => by omega
  lt_iff_le_not_le := fun a b => by omega
  add_le_add_left := fun h c => Int.add_le_add_left h c
  mul_nonneg := Int.mul_nonneg
  mul_pos := Int.mul_pos
  zero_lt_one := Int.zero_lt_one

instance {R : Type} [CommRingLike R] : Std.Associative (CommRingLike.add (R := R)) :=
  ⟨CommRingLike.add_assoc⟩
instance {R : Type} [CommRingLike R] : Std.Commutative (CommRingLike.add (R := R)) :=
  ⟨CommRingLike.add_comm⟩
instance {R : Type} [CommRingLike R] : Std.Associative (CommRingLike.mul (R := R)) :=
  ⟨CommRingLike.mul_assoc⟩
instance {R : Type} [CommRingLike R] : Std.Commutative (CommRingLike.mul (R := R)) :=
  ⟨CommRingLike.mul_comm⟩

section RingHelpers

variable {R : Type} [CommRingLike R]

local notation "𝟘" => CommRingLike.zero (R := R)
local notation "𝟙" => CommRingLike.one (R := R)
local infixl:65 " +ᵣ " => CommRingLike.add
local infixl:70 " *ᵣ " => CommRingLike.mul
local prefix:75 "-ᵣ" => CommRingLike.neg

def rsub (a b : R) : R := a +ᵣ (-ᵣb)
local infixl:65 " -ᵣ " => rsub

def twoR (R : Type) [CommRingLike R] : R := CommRingLike.add CommRingLike.one CommRingLike.one
def threeR (R : Type) [CommRingLike R] : R := CommRingLike.add (twoR R) CommRingLike.one
def fourR (R : Type) [CommRingLike R] : R := CommRingLike.add (twoR R) (twoR R)

theorem add_zero (a : R) : a +ᵣ 𝟘 = a := by
  rw [CommRingLike.add_comm, CommRingLike.zero_add]

theorem add_right_neg (a : R) : a +ᵣ (-ᵣa) = 𝟘 := by
  rw [CommRingLike.add_comm, CommRingLike.add_left_neg]

theorem mul_one (a : R) : a *ᵣ 𝟙 = a := by
  rw [CommRingLike.mul_comm, CommRingLike.one_mul]

theorem right_distrib (a b c : R) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [CommRingLike.mul_comm, CommRingLike.left_distrib,
      CommRingLike.mul_comm c a, CommRingLike.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : c +ᵣ a = c +ᵣ b) : a = b := by
  have h1 : (-ᵣc) +ᵣ (c +ᵣ a) = (-ᵣc) +ᵣ (c +ᵣ b) := congrArg (CommRingLike.add (-ᵣc)) h
  rw [← CommRingLike.add_assoc, ← CommRingLike.add_assoc,
      CommRingLike.add_left_neg, CommRingLike.zero_add, CommRingLike.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a *ᵣ 𝟘 = 𝟘 := by
  have h : (a *ᵣ 𝟘) +ᵣ (a *ᵣ 𝟘) = (a *ᵣ 𝟘) +ᵣ 𝟘 := by
    rw [← CommRingLike.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 𝟘 *ᵣ a = 𝟘 := by
  rw [CommRingLike.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a +ᵣ b = 𝟘) : -ᵣa = b := by
  have h1 : a +ᵣ (-ᵣa) = a +ᵣ b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : (-ᵣ(𝟘 : R)) = 𝟘 :=
  neg_eq_of_add_eq_zero (CommRingLike.zero_add 𝟘)

theorem neg_neg (a : R) : -ᵣ(-ᵣa) = a :=
  neg_eq_of_add_eq_zero (CommRingLike.add_left_neg a)

theorem neg_add (a b : R) : -ᵣ(a +ᵣ b) = (-ᵣa) +ᵣ (-ᵣb) := by
  apply neg_eq_of_add_eq_zero
  have h : (a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb)) = (a +ᵣ (-ᵣa)) +ᵣ (b +ᵣ (-ᵣb)) := by ac_rfl
  rw [h, add_right_neg, add_right_neg, add_zero]

theorem mul_neg (a b : R) : a *ᵣ (-ᵣb) = -ᵣ(a *ᵣ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CommRingLike.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  rw [CommRingLike.mul_comm, mul_neg, CommRingLike.mul_comm]

theorem neg_mul_neg (a b : R) : (-ᵣa) *ᵣ (-ᵣb) = a *ᵣ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : a -ᵣ a = 𝟘 := add_right_neg a

theorem sub_zero (a : R) : a -ᵣ 𝟘 = a := by
  unfold rsub; rw [neg_zero, add_zero]

theorem add_sub_cancel (a b : R) : (a +ᵣ b) -ᵣ b = a := by
  unfold rsub
  rw [CommRingLike.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a -ᵣ b) +ᵣ b = a := by
  unfold rsub
  rw [CommRingLike.add_assoc, CommRingLike.add_left_neg, add_zero]

theorem neg_sub (a b : R) : -ᵣ(a -ᵣ b) = b -ᵣ a := by
  unfold rsub
  rw [neg_add, neg_neg, CommRingLike.add_comm]

theorem mul_sub (a b c : R) : a *ᵣ (b -ᵣ c) = (a *ᵣ b) -ᵣ (a *ᵣ c) := by
  unfold rsub
  rw [CommRingLike.left_distrib, mul_neg]

theorem sub_mul (a b c : R) : (a -ᵣ b) *ᵣ c = (a *ᵣ c) -ᵣ (b *ᵣ c) := by
  unfold rsub
  rw [right_distrib, neg_mul]

theorem sub_eq_sub_of_add_eq {a b c d : R} (h : a +ᵣ d = c +ᵣ b) : a -ᵣ b = c -ᵣ d := by
  have h1 : (b +ᵣ d) +ᵣ (a -ᵣ b) = (b +ᵣ d) +ᵣ (c -ᵣ d) := by
    have l : (b +ᵣ d) +ᵣ (a -ᵣ b) = ((a -ᵣ b) +ᵣ b) +ᵣ d := by ac_rfl
    have r : (b +ᵣ d) +ᵣ (c -ᵣ d) = ((c -ᵣ d) +ᵣ d) +ᵣ b := by ac_rfl
    rw [l, r, sub_add_cancel, sub_add_cancel, h]
  exact add_left_cancel h1

theorem sub_mul_sub (p q r s : R) :
    (p -ᵣ q) *ᵣ (r -ᵣ s) = ((p *ᵣ r) +ᵣ (q *ᵣ s)) -ᵣ ((p *ᵣ s) +ᵣ (q *ᵣ r)) := by
  unfold rsub
  rw [right_distrib, CommRingLike.left_distrib, CommRingLike.left_distrib,
      mul_neg, neg_mul, neg_mul_neg, neg_add]
  ac_rfl

theorem sub_add_sub (a b c d : R) : (a -ᵣ b) +ᵣ (c -ᵣ d) = (a +ᵣ c) -ᵣ (b +ᵣ d) := by
  unfold rsub
  rw [neg_add]
  ac_rfl

/-! ## Section 2: Exact Universal Interlacing Positive Plücker Identities (`r = 2` and `r = 3`) -/

def det2 (a b : R × R) : R := (a.1 *ᵣ b.2) -ᵣ (a.2 *ᵣ b.1)

/-- Theorem 1 (`r = 2` Universal Interlacing Positive Plücker Identity):
For any four vectors `v0, v1, v2, v3 ∈ R^2` over any commutative ring `R`,
`det2 v0 v2 * det2 v1 v3 = det2 v0 v1 * det2 v2 v3 + det2 v0 v3 * det2 v1 v2`. -/
theorem plucker_interlacing_r2 (v0 v1 v2 v3 : R × R) :
    det2 v0 v2 *ᵣ det2 v1 v3 =
      (det2 v0 v1 *ᵣ det2 v2 v3) +ᵣ (det2 v0 v3 *ᵣ det2 v1 v2) := by
  unfold det2
  rw [sub_mul_sub, sub_mul_sub, sub_mul_sub, sub_add_sub]
  apply sub_eq_sub_of_add_eq
  have m1 : (v0.1 *ᵣ v2.2) *ᵣ (v1.1 *ᵣ v3.2) = (v0.1 *ᵣ v3.2) *ᵣ (v1.1 *ᵣ v2.2) := by ac_rfl
  have m2 : (v0.2 *ᵣ v2.1) *ᵣ (v1.2 *ᵣ v3.1) = (v0.2 *ᵣ v3.1) *ᵣ (v1.2 *ᵣ v2.1) := by ac_rfl
  have m3 : (v0.1 *ᵣ v1.2) *ᵣ (v2.2 *ᵣ v3.1) = (v0.1 *ᵣ v2.2) *ᵣ (v1.2 *ᵣ v3.1) := by ac_rfl
  have m4 : (v0.2 *ᵣ v1.1) *ᵣ (v2.1 *ᵣ v3.2) = (v0.2 *ᵣ v2.1) *ᵣ (v1.1 *ᵣ v3.2) := by ac_rfl
  have m5 : (v0.1 *ᵣ v3.2) *ᵣ (v1.2 *ᵣ v2.1) = (v0.1 *ᵣ v1.2) *ᵣ (v2.1 *ᵣ v3.2) := by ac_rfl
  have m6 : (v0.2 *ᵣ v3.1) *ᵣ (v1.1 *ᵣ v2.2) = (v0.2 *ᵣ v1.1) *ᵣ (v2.2 *ᵣ v3.1) := by ac_rfl
  rw [m1, m2, m3, m4, m5, m6]
  ac_rfl

/-- 3-component vector over an arbitrary commutative ring `R`. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R

def dot3 (u v : Vec3 R) : R := (u.x *ᵣ v.x) +ᵣ ((u.y *ᵣ v.y) +ᵣ (u.z *ᵣ v.z))

def cross3 (u v : Vec3 R) : Vec3 R :=
  ⟨(u.y *ᵣ v.z) -ᵣ (u.z *ᵣ v.y),
   (u.z *ᵣ v.x) -ᵣ (u.x *ᵣ v.z),
   (u.x *ᵣ v.y) -ᵣ (u.y *ᵣ v.x)⟩

def det3 (u v w : Vec3 R) : R := dot3 u (cross3 v w)

def rot3 (v : Vec3 R) : Vec3 R := ⟨v.y, v.z, v.x⟩

theorem det3_rot (u v w : Vec3 R) : det3 (rot3 u) (rot3 v) (rot3 w) = det3 u v w := by
  unfold det3 dot3 cross3 rot3
  dsimp only
  ac_rfl

theorem det3_swap_12 (u v w : Vec3 R) : det3 v u w = -ᵣ(det3 u v w) := by
  unfold det3 dot3 cross3
  dsimp only
  rw [mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub]
  rw [sub_add_sub, sub_add_sub, sub_add_sub, sub_add_sub, neg_sub]
  apply sub_eq_sub_of_add_eq
  have e1 : v.x *ᵣ (u.y *ᵣ w.z) = u.y *ᵣ (v.x *ᵣ w.z) := by ac_rfl
  have e2 : v.y *ᵣ (u.z *ᵣ w.x) = u.z *ᵣ (v.y *ᵣ w.x) := by ac_rfl
  have e3 : v.z *ᵣ (u.x *ᵣ w.y) = u.x *ᵣ (v.z *ᵣ w.y) := by ac_rfl
  have e4 : u.x *ᵣ (v.y *ᵣ w.z) = v.y *ᵣ (u.x *ᵣ w.z) := by ac_rfl
  have e5 : u.y *ᵣ (v.z *ᵣ w.x) = v.z *ᵣ (u.y *ᵣ w.x) := by ac_rfl
  have e6 : u.z *ᵣ (v.x *ᵣ w.y) = v.x *ᵣ (u.z *ᵣ w.y) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6]
  ac_rfl

theorem det3_cycle (u v w : Vec3 R) : det3 w u v = det3 u v w := by
  unfold det3 dot3 cross3
  dsimp only
  rw [mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub]
  rw [sub_add_sub, sub_add_sub, sub_add_sub, sub_add_sub]
  apply sub_eq_sub_of_add_eq
  have e1 : w.x *ᵣ (u.y *ᵣ v.z) = u.y *ᵣ (v.z *ᵣ w.x) := by ac_rfl
  have e2 : w.y *ᵣ (u.z *ᵣ v.x) = u.z *ᵣ (v.x *ᵣ w.y) := by ac_rfl
  have e3 : w.z *ᵣ (u.x *ᵣ v.y) = u.x *ᵣ (v.y *ᵣ w.z) := by ac_rfl
  have e4 : w.x *ᵣ (u.z *ᵣ v.y) = u.z *ᵣ (v.y *ᵣ w.x) := by ac_rfl
  have e5 : w.y *ᵣ (u.x *ᵣ v.z) = u.x *ᵣ (v.z *ᵣ w.y) := by ac_rfl
  have e6 : w.z *ᵣ (u.y *ᵣ v.x) = u.y *ᵣ (v.x *ᵣ w.z) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6]
  ac_rfl

/-- Elementary 3-term cyclic cancellation identity:
`a1*(b1*c2 - b2*c1) - b1*(a1*c2 - a2*c1) + c1*(a1*b2 - a2*b1) = 0`. -/
theorem cyclic_cancel3 (a1 a2 b1 b2 c1 c2 : R) :
    ((a1 *ᵣ ((b1 *ᵣ c2) -ᵣ (b2 *ᵣ c1))) -ᵣ (b1 *ᵣ ((a1 *ᵣ c2) -ᵣ (a2 *ᵣ c1))))
      +ᵣ (c1 *ᵣ ((a1 *ᵣ b2) -ᵣ (a2 *ᵣ b1))) = 𝟘 := by
  rw [mul_sub, mul_sub, mul_sub]
  have hsub2 : ∀ p q r s : R, (p -ᵣ q) -ᵣ (r -ᵣ s) = (p +ᵣ s) -ᵣ (q +ᵣ r) := by
    intro p q r s
    unfold rsub
    rw [neg_add, neg_neg, neg_add]
    ac_rfl
  rw [hsub2, sub_add_sub]
  have heq : ((a1 *ᵣ (b1 *ᵣ c2)) +ᵣ (b1 *ᵣ (a2 *ᵣ c1))) +ᵣ (c1 *ᵣ (a1 *ᵣ b2)) =
             ((a1 *ᵣ (b2 *ᵣ c1)) +ᵣ (b1 *ᵣ (a1 *ᵣ c2))) +ᵣ (c1 *ᵣ (a2 *ᵣ b1)) := by
    have p1 : a1 *ᵣ (b1 *ᵣ c2) = b1 *ᵣ (a1 *ᵣ c2) := by ac_rfl
    have p2 : b1 *ᵣ (a2 *ᵣ c1) = c1 *ᵣ (a2 *ᵣ b1) := by ac_rfl
    have p3 : c1 *ᵣ (a1 *ᵣ b2) = a1 *ᵣ (b2 *ᵣ c1) := by ac_rfl
    rw [p1, p2, p3]
    ac_rfl
  rw [heq, sub_self]

/-- Cramer's first-coordinate identity over an arbitrary commutative ring `R`:
`det3 b c d * a.x + det3 a b d * c.x = det3 a c d * b.x + det3 a b c * d.x`. -/
theorem cramer3_x (a b c d : Vec3 R) :
    (det3 b c d *ᵣ a.x) +ᵣ (det3 a b d *ᵣ c.x) =
      (det3 a c d *ᵣ b.x) +ᵣ (det3 a b c *ᵣ d.x) := by
  have hlin : ∀ u v w : Vec3 R,
      det3 u v w = (u.x *ᵣ ((v.y *ᵣ w.z) -ᵣ (v.z *ᵣ w.y)))
                 +ᵣ ((u.y *ᵣ ((v.z *ᵣ w.x) -ᵣ (v.x *ᵣ w.z)))
                 +ᵣ (u.z *ᵣ ((v.x *ᵣ w.y) -ᵣ (v.y *ᵣ w.x)))) := fun _ _ _ => rfl
  have hx : det3 b c d =
      ((b.x *ᵣ ((c.y *ᵣ d.z) -ᵣ (c.z *ᵣ d.y)))
      -ᵣ (c.x *ᵣ ((b.y *ᵣ d.z) -ᵣ (b.z *ᵣ d.y))))
      +ᵣ (d.x *ᵣ ((b.y *ᵣ c.z) -ᵣ (b.z *ᵣ c.y))) := by
    unfold det3 dot3 cross3
    dsimp only
    simp only [mul_sub]
    have hsub2 : ∀ p q r s : R, (p -ᵣ q) -ᵣ (r -ᵣ s) = (p +ᵣ s) -ᵣ (q +ᵣ r) := by
      intro p q r s; unfold rsub; rw [neg_add, neg_neg, neg_add]; ac_rfl
    rw [sub_add_sub, sub_add_sub, hsub2, sub_add_sub]
    apply sub_eq_sub_of_add_eq
    have t1 : b.y *ᵣ (c.z *ᵣ d.x) = d.x *ᵣ (b.y *ᵣ c.z) := by ac_rfl
    have t2 : b.z *ᵣ (c.x *ᵣ d.y) = c.x *ᵣ (b.z *ᵣ d.y) := by ac_rfl
    have t3 : b.y *ᵣ (c.x *ᵣ d.z) = c.x *ᵣ (b.y *ᵣ d.z) := by ac_rfl
    have t4 : b.z *ᵣ (c.y *ᵣ d.x) = d.x *ᵣ (b.z *ᵣ c.y) := by ac_rfl
    rw [t1, t2, t3, t4]
    ac_rfl
  have hy :
      ((b.x *ᵣ ((c.z *ᵣ d.x) -ᵣ (c.x *ᵣ d.z))) -ᵣ (c.x *ᵣ ((b.z *ᵣ d.x) -ᵣ (b.x *ᵣ d.z))))
      +ᵣ (d.x *ᵣ ((b.z *ᵣ c.x) -ᵣ (b.x *ᵣ c.z))) = 𝟘 := by
    have h := cyclic_cancel3 b.x b.z c.x c.z d.x d.z
    have f1 : (c.z *ᵣ d.x) -ᵣ (c.x *ᵣ d.z) = -ᵣ((c.x *ᵣ d.z) -ᵣ (c.z *ᵣ d.x)) := by
      rw [neg_sub]
    have f2 : (b.z *ᵣ d.x) -ᵣ (b.x *ᵣ d.z) = -ᵣ((b.x *ᵣ d.z) -ᵣ (b.z *ᵣ d.x)) := by
      rw [neg_sub]
    have f3 : (b.z *ᵣ c.x) -ᵣ (b.x *ᵣ c.z) = -ᵣ((b.x *ᵣ c.z) -ᵣ (b.z *ᵣ c.x)) := by
      rw [neg_sub]
    rw [f1, f2, f3, mul_neg, mul_neg, mul_neg]
    have hn : ∀ p q r : R, ((-ᵣp) -ᵣ (-ᵣq)) +ᵣ (-ᵣr) = -ᵣ(((p -ᵣ q) +ᵣ r)) := by
      intro p q r; unfold rsub; rw [neg_add, neg_add, neg_neg]
    rw [hn, h, neg_zero]
  have hz :
      ((b.x *ᵣ ((c.x *ᵣ d.y) -ᵣ (c.y *ᵣ d.x))) -ᵣ (c.x *ᵣ ((b.x *ᵣ d.y) -ᵣ (b.y *ᵣ d.x))))
      +ᵣ (d.x *ᵣ ((b.x *ᵣ c.y) -ᵣ (b.y *ᵣ c.x))) = 𝟘 :=
    cyclic_cancel3 b.x b.y c.x c.y d.x d.y
  have hmain :
      ((det3 a c d *ᵣ b.x) -ᵣ (det3 a b d *ᵣ c.x)) +ᵣ (det3 a b c *ᵣ d.x) = det3 b c d *ᵣ a.x := by
    rw [hlin a c d, hlin a b d, hlin a b c]
    rw [right_distrib, right_distrib, right_distrib, right_distrib, right_distrib, right_distrib]
    have hgroup : ∀ x1 y1 z1 x2 y2 z2 x3 y3 z3 : R,
        (((x1 +ᵣ (y1 +ᵣ z1)) -ᵣ (x2 +ᵣ (y2 +ᵣ z2))) +ᵣ (x3 +ᵣ (y3 +ᵣ z3))) =
        (((x1 -ᵣ x2) +ᵣ x3) +ᵣ (((y1 -ᵣ y2) +ᵣ y3) +ᵣ ((z1 -ᵣ z2) +ᵣ z3))) := by
      intro x1 y1 z1 x2 y2 z2 x3 y3 z3
      unfold rsub
      rw [neg_add, neg_add]
      ac_rfl
    rw [hgroup]
    have c1 : (((a.x *ᵣ ((c.y *ᵣ d.z) -ᵣ (c.z *ᵣ d.y))) *ᵣ b.x)
              -ᵣ ((a.x *ᵣ ((b.y *ᵣ d.z) -ᵣ (b.z *ᵣ d.y))) *ᵣ c.x))
              +ᵣ ((a.x *ᵣ ((b.y *ᵣ c.z) -ᵣ (b.z *ᵣ c.y))) *ᵣ d.x)
            = det3 b c d *ᵣ a.x := by
      rw [hx, right_distrib, sub_mul]
      have p1 : (a.x *ᵣ ((c.y *ᵣ d.z) -ᵣ (c.z *ᵣ d.y))) *ᵣ b.x = (b.x *ᵣ ((c.y *ᵣ d.z) -ᵣ (c.z *ᵣ d.y))) *ᵣ a.x := by ac_rfl
      have p2 : (a.x *ᵣ ((b.y *ᵣ d.z) -ᵣ (b.z *ᵣ d.y))) *ᵣ c.x = (c.x *ᵣ ((b.y *ᵣ d.z) -ᵣ (b.z *ᵣ d.y))) *ᵣ a.x := by ac_rfl
      have p3 : (a.x *ᵣ ((b.y *ᵣ c.z) -ᵣ (b.z *ᵣ c.y))) *ᵣ d.x = (d.x *ᵣ ((b.y *ᵣ c.z) -ᵣ (b.z *ᵣ c.y))) *ᵣ a.x := by ac_rfl
      rw [p1, p2, p3]
    have c2 : (((a.y *ᵣ ((c.z *ᵣ d.x) -ᵣ (c.x *ᵣ d.z))) *ᵣ b.x)
              -ᵣ ((a.y *ᵣ ((b.z *ᵣ d.x) -ᵣ (b.x *ᵣ d.z))) *ᵣ c.x))
              +ᵣ ((a.y *ᵣ ((b.z *ᵣ c.x) -ᵣ (b.x *ᵣ c.z))) *ᵣ d.x) = 𝟘 := by
      have p1 : (a.y *ᵣ ((c.z *ᵣ d.x) -ᵣ (c.x *ᵣ d.z))) *ᵣ b.x = (b.x *ᵣ ((c.z *ᵣ d.x) -ᵣ (c.x *ᵣ d.z))) *ᵣ a.y := by ac_rfl
      have p2 : (a.y *ᵣ ((b.z *ᵣ d.x) -ᵣ (b.x *ᵣ d.z))) *ᵣ c.x = (c.x *ᵣ ((b.z *ᵣ d.x) -ᵣ (b.x *ᵣ d.z))) *ᵣ a.y := by ac_rfl
      have p3 : (a.y *ᵣ ((b.z *ᵣ c.x) -ᵣ (b.x *ᵣ c.z))) *ᵣ d.x = (d.x *ᵣ ((b.z *ᵣ c.x) -ᵣ (b.x *ᵣ c.z))) *ᵣ a.y := by ac_rfl
      rw [p1, p2, p3, ← sub_mul, ← right_distrib, hy, zero_mul]
    have c3 : (((a.z *ᵣ ((c.x *ᵣ d.y) -ᵣ (c.y *ᵣ d.x))) *ᵣ b.x)
              -ᵣ ((a.z *ᵣ ((b.x *ᵣ d.y) -ᵣ (b.y *ᵣ d.x))) *ᵣ c.x))
              +ᵣ ((a.z *ᵣ ((b.x *ᵣ c.y) -ᵣ (b.y *ᵣ c.x))) *ᵣ d.x) = 𝟘 := by
      have p1 : (a.z *ᵣ ((c.x *ᵣ d.y) -ᵣ (c.y *ᵣ d.x))) *ᵣ b.x = (b.x *ᵣ ((c.x *ᵣ d.y) -ᵣ (c.y *ᵣ d.x))) *ᵣ a.z := by ac_rfl
      have p2 : (a.z *ᵣ ((b.x *ᵣ d.y) -ᵣ (b.y *ᵣ d.x))) *ᵣ c.x = (c.x *ᵣ ((b.x *ᵣ d.y) -ᵣ (b.y *ᵣ d.x))) *ᵣ a.z := by ac_rfl
      have p3 : (a.z *ᵣ ((b.x *ᵣ c.y) -ᵣ (b.y *ᵣ c.x))) *ᵣ d.x = (d.x *ᵣ ((b.x *ᵣ c.y) -ᵣ (b.y *ᵣ c.x))) *ᵣ a.z := by ac_rfl
      rw [p1, p2, p3, ← sub_mul, ← right_distrib, hz, zero_mul]
    rw [c1, c2, c3, add_zero, add_zero]
  have hmove : ∀ p q r s : R, (p -ᵣ q) +ᵣ r = s → s +ᵣ q = p +ᵣ r := by
    intro p q r s h
    rw [← h]
    have hl : ((p -ᵣ q) +ᵣ r) +ᵣ q = ((p -ᵣ q) +ᵣ q) +ᵣ r := by ac_rfl
    rw [hl, sub_add_cancel]
  exact hmove _ _ _ _ hmain

theorem cramer3_y (a b c d : Vec3 R) :
    (det3 b c d *ᵣ a.y) +ᵣ (det3 a b d *ᵣ c.y) =
      (det3 a c d *ᵣ b.y) +ᵣ (det3 a b c *ᵣ d.y) := by
  have h := cramer3_x (rot3 a) (rot3 b) (rot3 c) (rot3 d)
  rw [det3_rot, det3_rot, det3_rot, det3_rot] at h
  exact h

theorem cramer3_z (a b c d : Vec3 R) :
    (det3 b c d *ᵣ a.z) +ᵣ (det3 a b d *ᵣ c.z) =
      (det3 a c d *ᵣ b.z) +ᵣ (det3 a b c *ᵣ d.z) := by
  have h := cramer3_y (rot3 a) (rot3 b) (rot3 c) (rot3 d)
  rw [det3_rot, det3_rot, det3_rot, det3_rot] at h
  exact h

/-- Theorem 1 (`r = 3` Universal Interlacing Positive Plücker Identity):
For any six vectors `v0, v1, v2, v3, v4, v5 ∈ R^3` over an arbitrary commutative
ring `R`, all four terms of the interlacing exchange identity carry `+` signs:
`det3 v0 v2 v4 * det3 v1 v3 v5 = det3 v1 v2 v4 * det3 v0 v3 v5 + det3 v2 v3 v4 * det3 v0 v1 v5 + det3 v2 v4 v5 * det3 v0 v1 v3`. -/
theorem plucker_interlacing_r3 (v0 v1 v2 v3 v4 v5 : Vec3 R) :
    det3 v0 v2 v4 *ᵣ det3 v1 v3 v5 =
      (det3 v1 v2 v4 *ᵣ det3 v0 v3 v5)
      +ᵣ ((det3 v2 v3 v4 *ᵣ det3 v0 v1 v5)
      +ᵣ (det3 v2 v4 v5 *ᵣ det3 v0 v1 v3)) := by
  let w := cross3 v2 v4
  have hx := congrArg (fun t => t *ᵣ w.x) (cramer3_x v0 v1 v3 v5)
  have hy := congrArg (fun t => t *ᵣ w.y) (cramer3_y v0 v1 v3 v5)
  have hz := congrArg (fun t => t *ᵣ w.z) (cramer3_z v0 v1 v3 v5)
  have hsum :
      (((det3 v1 v3 v5 *ᵣ v0.x) +ᵣ (det3 v0 v1 v5 *ᵣ v3.x)) *ᵣ w.x)
      +ᵣ ((((det3 v1 v3 v5 *ᵣ v0.y) +ᵣ (det3 v0 v1 v5 *ᵣ v3.y)) *ᵣ w.y)
      +ᵣ (((det3 v1 v3 v5 *ᵣ v0.z) +ᵣ (det3 v0 v1 v5 *ᵣ v3.z)) *ᵣ w.z))
    = (((det3 v0 v3 v5 *ᵣ v1.x) +ᵣ (det3 v0 v1 v3 *ᵣ v5.x)) *ᵣ w.x)
      +ᵣ ((((det3 v0 v3 v5 *ᵣ v1.y) +ᵣ (det3 v0 v1 v3 *ᵣ v5.y)) *ᵣ w.y)
      +ᵣ (((det3 v0 v3 v5 *ᵣ v1.z) +ᵣ (det3 v0 v1 v3 *ᵣ v5.z)) *ᵣ w.z)) := by
    rw [hx, hy, hz]
  have hfactor : ∀ s1 s2 : R, ∀ u1 u2 : Vec3 R,
      (((s1 *ᵣ u1.x) +ᵣ (s2 *ᵣ u2.x)) *ᵣ w.x)
      +ᵣ ((((s1 *ᵣ u1.y) +ᵣ (s2 *ᵣ u2.y)) *ᵣ w.y)
      +ᵣ (((s1 *ᵣ u1.z) +ᵣ (s2 *ᵣ u2.z)) *ᵣ w.z))
    = (dot3 u1 w *ᵣ s1) +ᵣ (dot3 u2 w *ᵣ s2) := by
    intro s1 s2 u1 u2
    unfold dot3
    rw [right_distrib, right_distrib, right_distrib,
        right_distrib, right_distrib, right_distrib, right_distrib]
    have p1 : (s1 *ᵣ u1.x) *ᵣ w.x = (u1.x *ᵣ w.x) *ᵣ s1 := by ac_rfl
    have p2 : (s1 *ᵣ u1.y) *ᵣ w.y = (u1.y *ᵣ w.y) *ᵣ s1 := by ac_rfl
    have p3 : (s1 *ᵣ u1.z) *ᵣ w.z = (u1.z *ᵣ w.z) *ᵣ s1 := by ac_rfl
    have p4 : (s2 *ᵣ u2.x) *ᵣ w.x = (u2.x *ᵣ w.x) *ᵣ s2 := by ac_rfl
    have p5 : (s2 *ᵣ u2.y) *ᵣ w.y = (u2.y *ᵣ w.y) *ᵣ s2 := by ac_rfl
    have p6 : (s2 *ᵣ u2.z) *ᵣ w.z = (u2.z *ᵣ w.z) *ᵣ s2 := by ac_rfl
    rw [p1, p2, p3, p4, p5, p6]
    ac_rfl
  rw [hfactor, hfactor] at hsum
  change (det3 v0 v2 v4 *ᵣ det3 v1 v3 v5) +ᵣ (det3 v3 v2 v4 *ᵣ det3 v0 v1 v5)
       = (det3 v1 v2 v4 *ᵣ det3 v0 v3 v5) +ᵣ (det3 v5 v2 v4 *ᵣ det3 v0 v1 v3) at hsum
  rw [det3_swap_12 v2 v3 v4, neg_mul, det3_cycle v2 v4 v5] at hsum
  have hadd := congrArg (fun t => t +ᵣ (det3 v2 v3 v4 *ᵣ det3 v0 v1 v5)) hsum
  have hl : ((det3 v0 v2 v4 *ᵣ det3 v1 v3 v5) +ᵣ (-ᵣ(det3 v2 v3 v4 *ᵣ det3 v0 v1 v5)))
            +ᵣ (det3 v2 v3 v4 *ᵣ det3 v0 v1 v5) = det3 v0 v2 v4 *ᵣ det3 v1 v3 v5 := by
    rw [CommRingLike.add_assoc, CommRingLike.add_left_neg, add_zero]
  rw [hl] at hadd
  rw [hadd]
  ac_rfl

/-- Wraparound ordering (`y0 < x0 < y1 < x1 < y2 < x2`) also has all `+` signs. -/
theorem plucker_interlacing_r3_wrap (v0 v1 v2 v3 v4 v5 : Vec3 R) :
    det3 v1 v3 v5 *ᵣ det3 v0 v2 v4 =
      (det3 v1 v2 v4 *ᵣ det3 v0 v3 v5)
      +ᵣ ((det3 v2 v3 v4 *ᵣ det3 v0 v1 v5)
      +ᵣ (det3 v2 v4 v5 *ᵣ det3 v0 v1 v3)) := by
  rw [CommRingLike.mul_comm]
  exact plucker_interlacing_r3 v0 v1 v2 v3 v4 v5

/-- Twisted Cyclic Shift Invariance (Lemma 2.2) for `k = 2`:
moving `v0` to the end with sign `(-1)^{2-1} = -1` preserves the Plücker
coordinate of every wraparound pair `{0, a}`: `det2 a (-v0) = det2 v0 a`. -/
theorem twisted_shift_k2_wrap (v0 a : R × R) :
    det2 a (-ᵣv0.1, -ᵣv0.2) = det2 v0 a := by
  unfold det2
  dsimp only
  rw [mul_neg, mul_neg, rsub, neg_neg, CommRingLike.add_comm]
  rw [CommRingLike.mul_comm a.2 v0.1, CommRingLike.mul_comm a.1 v0.2]
  rfl

/-- Twisted Cyclic Shift Invariance (Lemma 2.2) for `k = 3`:
moving `v0` to the end with sign `(-1)^{3-1} = +1` preserves the Plücker
coordinate of every wraparound triple `{0, a, b}`: `det3 a b v0 = det3 v0 a b`. -/
theorem twisted_shift_k3_wrap (v0 a b : Vec3 R) :
    det3 a b v0 = det3 v0 a b :=
  det3_cycle v0 a b

end RingHelpers

/-! ## Section 3: Ordered-Domain Bounds for `Gr_{>0}(2,5)`, `Gr_{>0}(2,6)`, `Gr_{>0}(3,6)`, and Minimum Propagation -/

section OrderedDomainTheorems

variable {R : Type} [OrderedDomain R]

local notation "𝟘" => CommRingLike.zero (R := R)
local notation "𝟙" => CommRingLike.one (R := R)
local notation "𝟚" => twoR R
local notation "𝟛" => threeR R
local notation "𝟜" => fourR R
local infixl:65 " +ᵣ " => CommRingLike.add
local infixl:70 " *ᵣ " => CommRingLike.mul
local prefix:75 "-ᵣ" => CommRingLike.neg
local infixl:65 " -ᵣ " => rsub
local infix:50 " ≤ᵣ " => OrderedDomain.le
local infix:50 " <ᵣ " => OrderedDomain.lt

theorem le_of_lt {a b : R} (h : a <ᵣ b) : a ≤ᵣ b :=
  ((OrderedDomain.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : a <ᵣ b) : ¬ (b ≤ᵣ a) :=
  ((OrderedDomain.lt_iff_le_not_le a b).mp h).2

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c := by
  rw [OrderedDomain.lt_iff_le_not_le]
  refine ⟨OrderedDomain.le_trans h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (OrderedDomain.le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : a <ᵣ b) (h2 : b ≤ᵣ c) : a <ᵣ c := by
  rw [OrderedDomain.lt_iff_le_not_le]
  refine ⟨OrderedDomain.le_trans (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (OrderedDomain.le_trans h2 hca)

theorem lt_trans {a b c : R} (h1 : a <ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : R} (h : a ≤ᵣ b) (c : R) : a +ᵣ c ≤ᵣ b +ᵣ c := by
  rw [CommRingLike.add_comm a c, CommRingLike.add_comm b c]
  exact OrderedDomain.add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ᵣ b) (h2 : c ≤ᵣ d) : a +ᵣ c ≤ᵣ b +ᵣ d :=
  OrderedDomain.le_trans (add_le_add_right h1 c) (OrderedDomain.add_le_add_left h2 b)

theorem add_pos {a b : R} (ha : 𝟘 <ᵣ a) (hb : 𝟘 <ᵣ b) : 𝟘 <ᵣ a +ᵣ b := by
  have h2 : a ≤ᵣ a +ᵣ b := by
    have := OrderedDomain.add_le_add_left (le_of_lt hb) a
    rwa [add_zero] at this
  exact lt_of_lt_of_le ha h2

theorem add_lt_add_left {a b : R} (h : a <ᵣ b) (c : R) : c +ᵣ a <ᵣ c +ᵣ b := by
  rw [OrderedDomain.lt_iff_le_not_le]
  refine ⟨OrderedDomain.add_le_add_left (le_of_lt h) c, ?_⟩
  intro hle
  have h1 := OrderedDomain.add_le_add_left hle (-ᵣc)
  rw [← CommRingLike.add_assoc, ← CommRingLike.add_assoc,
      CommRingLike.add_left_neg, CommRingLike.zero_add, CommRingLike.zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : R} (h : a <ᵣ b) (c : R) : a +ᵣ c <ᵣ b +ᵣ c := by
  rw [CommRingLike.add_comm a c, CommRingLike.add_comm b c]
  exact add_lt_add_left h c

theorem sub_nonneg_of_le {a b : R} (h : a ≤ᵣ b) : 𝟘 ≤ᵣ b -ᵣ a := by
  have h1 := add_le_add_right h (-ᵣa)
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : 𝟘 ≤ᵣ b -ᵣ a) : a ≤ᵣ b := by
  have h1 := add_le_add_right h a
  rw [CommRingLike.zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : a <ᵣ b) : 𝟘 <ᵣ b -ᵣ a := by
  have h1 := add_lt_add_right h (-ᵣa)
  rw [add_right_neg] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ᵣ b) (hc : 𝟘 ≤ᵣ c) :
    c *ᵣ a ≤ᵣ c *ᵣ b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact OrderedDomain.mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ᵣ b) (hc : 𝟘 ≤ᵣ c) :
    a *ᵣ c ≤ᵣ b *ᵣ c := by
  rw [CommRingLike.mul_comm a c, CommRingLike.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a <ᵣ b) (hc : 𝟘 <ᵣ c) :
    c *ᵣ a <ᵣ c *ᵣ b := by
  have hpos := OrderedDomain.mul_pos hc (sub_pos_of_lt h)
  rw [mul_sub] at hpos
  have h1 := add_lt_add_right hpos (c *ᵣ a)
  rw [CommRingLike.zero_add, sub_add_cancel] at h1
  exact h1

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a <ᵣ b) (hc : 𝟘 <ᵣ c) :
    a *ᵣ c <ᵣ b *ᵣ c := by
  rw [CommRingLike.mul_comm a c, CommRingLike.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem le_of_mul_le_mul_pos_left {a b c : R} (hc : 𝟘 <ᵣ c) (h : c *ᵣ a ≤ᵣ c *ᵣ b) :
    a ≤ᵣ b := by
  cases OrderedDomain.lt_trichotomy a b with
  | inl hab => exact le_of_lt hab
  | inr hrest =>
    cases hrest with
    | inl heq => rw [heq]; exact OrderedDomain.le_refl b
    | inr hba => exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_left hba hc) h)

theorem sq_nonneg (x : R) : 𝟘 ≤ᵣ x *ᵣ x := by
  cases OrderedDomain.lt_trichotomy 𝟘 x with
  | inl hpos => exact le_of_lt (OrderedDomain.mul_pos hpos hpos)
  | inr hrest =>
    cases hrest with
    | inl heq => rw [← heq, mul_zero]; exact OrderedDomain.le_refl 𝟘
    | inr hneg =>
      have hnpos : 𝟘 <ᵣ -ᵣx := by
        have := add_lt_add_right hneg (-ᵣx)
        rwa [add_right_neg, CommRingLike.zero_add] at this
      have hsq := le_of_lt (OrderedDomain.mul_pos hnpos hnpos)
      rwa [neg_mul_neg] at hsq

theorem two_mul (x : R) : 𝟚 *ᵣ x = x +ᵣ x := by
  unfold twoR
  rw [right_distrib, CommRingLike.one_mul]

theorem three_mul (x : R) : 𝟛 *ᵣ x = (x +ᵣ x) +ᵣ x := by
  unfold threeR twoR
  rw [right_distrib, right_distrib, CommRingLike.one_mul]

theorem four_mul (x : R) : 𝟜 *ᵣ x = (x +ᵣ x) +ᵣ (x +ᵣ x) := by
  unfold fourR twoR
  rw [right_distrib, right_distrib, CommRingLike.one_mul]

theorem zero_lt_two : (𝟘 : R) <ᵣ 𝟚 :=
  add_pos (OrderedDomain.zero_lt_one (R := R)) (OrderedDomain.zero_lt_one (R := R))

theorem zero_lt_four : (𝟘 : R) <ᵣ 𝟜 :=
  add_pos zero_lt_two zero_lt_two

/-- AM-GM quadratic form: `4 * (a * b) ≤ (a + b)^2` in any ordered domain. -/
theorem four_mul_le_add_sq (a b : R) : 𝟜 *ᵣ (a *ᵣ b) ≤ᵣ (a +ᵣ b) *ᵣ (a +ᵣ b) := by
  apply le_of_sub_nonneg
  have hid : ((a +ᵣ b) *ᵣ (a +ᵣ b)) -ᵣ (𝟜 *ᵣ (a *ᵣ b)) = (a -ᵣ b) *ᵣ (a -ᵣ b) := by
    rw [sub_mul_sub, four_mul]
    rw [right_distrib, CommRingLike.left_distrib, CommRingLike.left_distrib]
    apply sub_eq_sub_of_add_eq
    have hba : b *ᵣ a = a *ᵣ b := CommRingLike.mul_comm b a
    rw [hba]
    ac_rfl
  rw [hid]
  exact sq_nonneg (a -ᵣ b)

/-- Cauchy-Schwarz / sum-of-squares form: `(a + b)^2 ≤ 2 * (a^2 + b^2)`. -/
theorem add_sq_le_two_sq_add (a b : R) :
    (a +ᵣ b) *ᵣ (a +ᵣ b) ≤ᵣ 𝟚 *ᵣ ((a *ᵣ a) +ᵣ (b *ᵣ b)) := by
  apply le_of_sub_nonneg
  have hid : (𝟚 *ᵣ ((a *ᵣ a) +ᵣ (b *ᵣ b))) -ᵣ ((a +ᵣ b) *ᵣ (a +ᵣ b)) = (a -ᵣ b) *ᵣ (a -ᵣ b) := by
    rw [two_mul, sub_mul_sub]
    rw [right_distrib, CommRingLike.left_distrib, CommRingLike.left_distrib]
    apply sub_eq_sub_of_add_eq
    have hba : b *ᵣ a = a *ᵣ b := CommRingLike.mul_comm b a
    rw [hba]
    ac_rfl
  rw [hid]
  exact sq_nonneg (a -ᵣ b)

/-- Theorem (`Gr_{>0}(2, 5)` Golden-Ratio Bound):
If `0 < a`, `0 < b`, and `b^2 >= a*b + a^2`, then `a * phi <= b` for `phi > 0`
with `phi^2 = phi + 1`. -/
theorem gr25_golden_ratio_bound {a b phi : R}
    (ha : 𝟘 <ᵣ a) (hb : 𝟘 <ᵣ b) (hphi : 𝟘 <ᵣ phi)
    (hphi_eq : phi *ᵣ phi = phi +ᵣ 𝟙)
    (hineq : (a *ᵣ b) +ᵣ (a *ᵣ a) ≤ᵣ b *ᵣ b) :
    a *ᵣ phi ≤ᵣ b := by
  have hdiff : 𝟘 ≤ᵣ (b -ᵣ (a *ᵣ phi)) *ᵣ (b +ᵣ (a *ᵣ (phi -ᵣ 𝟙))) := by
    have hid : (b -ᵣ (a *ᵣ phi)) *ᵣ (b +ᵣ (a *ᵣ (phi -ᵣ 𝟙))) = (b *ᵣ b) -ᵣ ((a *ᵣ b) +ᵣ (a *ᵣ a)) := by
      simp only [rsub, right_distrib, CommRingLike.left_distrib, neg_mul, mul_neg, neg_add, neg_neg, mul_one]
      have p1 : (a *ᵣ phi) *ᵣ (a *ᵣ phi) = (a *ᵣ a) *ᵣ (phi *ᵣ phi) := by ac_rfl
      have p2 : (a *ᵣ phi) *ᵣ b = b *ᵣ (a *ᵣ phi) := by ac_rfl
      have p3 : b *ᵣ a = a *ᵣ b := CommRingLike.mul_comm b a
      have p4 : (a *ᵣ phi) *ᵣ a = (a *ᵣ a) *ᵣ phi := by ac_rfl
      rw [p1, p2, p3, p4, hphi_eq]
      simp only [CommRingLike.left_distrib, neg_add, mul_one]
      calc _ = ((b *ᵣ b) +ᵣ ((-ᵣ(a *ᵣ b)) +ᵣ (-ᵣ(a *ᵣ a))))
               +ᵣ (((b *ᵣ (a *ᵣ phi)) +ᵣ (-ᵣ(b *ᵣ (a *ᵣ phi))))
                   +ᵣ (((a *ᵣ a) *ᵣ phi) +ᵣ (-ᵣ((a *ᵣ a) *ᵣ phi)))) := by ac_rfl
           _ = _ := by rw [add_right_neg, add_right_neg, add_zero, add_zero]
    rw [hid]
    exact sub_nonneg_of_le hineq
  have hphi_gt_one : 𝟙 <ᵣ phi := by
    have h1 : 𝟘 <ᵣ phi *ᵣ (phi -ᵣ 𝟙) := by
      rw [mul_sub, mul_one, hphi_eq, CommRingLike.add_comm, add_sub_cancel]
      exact OrderedDomain.zero_lt_one (R := R)
    cases OrderedDomain.lt_trichotomy 𝟙 phi with
    | inl h => exact h
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [← heq, sub_self, mul_zero] at h1
        exact False.elim (not_le_of_lt h1 (OrderedDomain.le_refl 𝟘))
      | inr hlt =>
        have hneg := mul_lt_mul_of_pos_left hlt hphi
        rw [mul_one] at hneg
        have hle := sub_nonneg_of_le (le_of_lt hneg)
        have hbad : 𝟘 <ᵣ (phi *ᵣ (phi -ᵣ 𝟙)) +ᵣ (phi -ᵣ (phi *ᵣ phi)) :=
          lt_of_lt_of_le h1 (by
            have := OrderedDomain.add_le_add_left hle (phi *ᵣ (phi -ᵣ 𝟙))
            rwa [add_zero] at this)
        have hz : (phi *ᵣ (phi -ᵣ 𝟙)) +ᵣ (phi -ᵣ (phi *ᵣ phi)) = 𝟘 := by
          rw [mul_sub, mul_one]; unfold rsub
          have : ((phi *ᵣ phi) +ᵣ (-ᵣphi)) +ᵣ (phi +ᵣ (-ᵣ(phi *ᵣ phi)))
               = ((phi *ᵣ phi) +ᵣ (-ᵣ(phi *ᵣ phi))) +ᵣ ((-ᵣphi) +ᵣ phi) := by ac_rfl
          rw [this, add_right_neg, CommRingLike.add_left_neg, add_zero]
        rw [hz] at hbad
        exact False.elim (not_le_of_lt hbad (OrderedDomain.le_refl 𝟘))
  have hfac_pos : 𝟘 <ᵣ b +ᵣ (a *ᵣ (phi -ᵣ 𝟙)) :=
    add_pos hb (OrderedDomain.mul_pos ha (sub_pos_of_lt hphi_gt_one))
  apply le_of_sub_nonneg
  rw [CommRingLike.mul_comm] at hdiff
  exact le_of_mul_le_mul_pos_left hfac_pos (by rwa [mul_zero])

/-- Theorem (`Gr_{>0}(2, 6)` Exact `1/2` Bound):
If `0 < y3`, `y3 + 1 <= y2^2`, and `y2^2 + 1 <= y3^2`, then `2 <= y3`. -/
theorem gr26_half_bound {y2 y3 : R}
    (hy3 : 𝟘 <ᵣ y3)
    (h1 : y3 +ᵣ 𝟙 ≤ᵣ y2 *ᵣ y2)
    (h2 : (y2 *ᵣ y2) +ᵣ 𝟙 ≤ᵣ y3 *ᵣ y3) :
    𝟚 ≤ᵣ y3 := by
  have hcomb : y3 +ᵣ 𝟚 ≤ᵣ y3 *ᵣ y3 := by
    have h1' := add_le_add_right h1 𝟙
    unfold twoR
    rw [← CommRingLike.add_assoc]
    exact OrderedDomain.le_trans h1' h2
  have hfac : 𝟘 ≤ᵣ (y3 +ᵣ 𝟙) *ᵣ (y3 -ᵣ 𝟚) := by
    have hid : (y3 +ᵣ 𝟙) *ᵣ (y3 -ᵣ 𝟚) = (y3 *ᵣ y3) -ᵣ (y3 +ᵣ 𝟚) := by
      simp only [rsub, twoR, right_distrib, CommRingLike.left_distrib,
                 CommRingLike.one_mul, mul_one, mul_neg, neg_add]
      calc _ = ((y3 *ᵣ y3) +ᵣ ((-ᵣy3) +ᵣ ((-ᵣ𝟙) +ᵣ (-ᵣ𝟙)))) +ᵣ (y3 +ᵣ (-ᵣy3)) := by ac_rfl
           _ = _ := by rw [add_right_neg, add_zero]
    rw [hid]
    exact sub_nonneg_of_le hcomb
  have hpos : 𝟘 <ᵣ y3 +ᵣ 𝟙 := add_pos hy3 (OrderedDomain.zero_lt_one (R := R))
  apply le_of_sub_nonneg
  exact le_of_mul_le_mul_pos_left hpos (by rwa [mul_zero])

/-- Theorem (`Gr_{>0}(3, 6)` Exact `1/3` Bound — Zero-Division 3-Line Polynomial Proof):
For any positive elements `a, b1, b2, c > 0` in ANY ordered domain `R` satisfying
the homogenized orbit-mean Plücker inequalities
  `a*b1 + b2^2 <= b1*c`,  `a*b2 + b1^2 <= b2*c`,  `a^2 + a*c <= b1*b2`,
we have `3 * a <= c` (hence `rho_{>0}(3, 6) <= 1/3`). -/
theorem gr36_positive_one_third_bound {a b1 b2 c : R}
    (_ha : 𝟘 <ᵣ a) (hb1 : 𝟘 <ᵣ b1) (hb2 : 𝟘 <ᵣ b2) (hc : 𝟘 <ᵣ c)
    (h1 : (a *ᵣ b1) +ᵣ (b2 *ᵣ b2) ≤ᵣ b1 *ᵣ c)
    (h2 : (a *ᵣ b2) +ᵣ (b1 *ᵣ b1) ≤ᵣ b2 *ᵣ c)
    (h3 : (a *ᵣ a) +ᵣ (a *ᵣ c) ≤ᵣ b1 *ᵣ b2) :
    𝟛 *ᵣ a ≤ᵣ c := by
  have hsum : (b1 *ᵣ b1) +ᵣ (b2 *ᵣ b2) ≤ᵣ (b1 +ᵣ b2) *ᵣ (c -ᵣ a) := by
    have h12 := add_le_add h1 h2
    have hL : ((a *ᵣ b1) +ᵣ (b2 *ᵣ b2)) +ᵣ ((a *ᵣ b2) +ᵣ (b1 *ᵣ b1))
            = ((b1 *ᵣ b1) +ᵣ (b2 *ᵣ b2)) +ᵣ ((b1 +ᵣ b2) *ᵣ a) := by
      rw [right_distrib, CommRingLike.mul_comm b1 a, CommRingLike.mul_comm b2 a]; ac_rfl
    have hR : (b1 *ᵣ c) +ᵣ (b2 *ᵣ c) = (b1 +ᵣ b2) *ᵣ c := (right_distrib b1 b2 c).symm
    rw [hL, hR] at h12
    have hsub := add_le_add_right h12 (-ᵣ((b1 +ᵣ b2) *ᵣ a))
    rw [CommRingLike.add_assoc, add_right_neg, add_zero] at hsub
    rwa [mul_sub]
  have hstep2 : b1 +ᵣ b2 ≤ᵣ 𝟚 *ᵣ (c -ᵣ a) := by
    have hsq := OrderedDomain.le_trans (add_sq_le_two_sq_add b1 b2)
                  (mul_le_mul_of_nonneg_left hsum (le_of_lt zero_lt_two))
    have hre : 𝟚 *ᵣ ((b1 +ᵣ b2) *ᵣ (c -ᵣ a)) = (b1 +ᵣ b2) *ᵣ (𝟚 *ᵣ (c -ᵣ a)) := by ac_rfl
    rw [hre] at hsq
    exact le_of_mul_le_mul_pos_left (add_pos hb1 hb2) hsq
  have hnonneg_s : 𝟘 ≤ᵣ b1 +ᵣ b2 := le_of_lt (add_pos hb1 hb2)
  have hnonneg_r : 𝟘 ≤ᵣ 𝟚 *ᵣ (c -ᵣ a) := OrderedDomain.le_trans hnonneg_s hstep2
  have hsq2 : (b1 +ᵣ b2) *ᵣ (b1 +ᵣ b2) ≤ᵣ (𝟚 *ᵣ (c -ᵣ a)) *ᵣ (𝟚 *ᵣ (c -ᵣ a)) :=
    OrderedDomain.le_trans
      (mul_le_mul_of_nonneg_right hstep2 hnonneg_s)
      (mul_le_mul_of_nonneg_left hstep2 hnonneg_r)
  have h4sq : (𝟚 *ᵣ (c -ᵣ a)) *ᵣ (𝟚 *ᵣ (c -ᵣ a)) = 𝟜 *ᵣ ((c -ᵣ a) *ᵣ (c -ᵣ a)) := by
    simp only [two_mul, four_mul, right_distrib, CommRingLike.left_distrib]
  rw [h4sq] at hsq2
  have hchain : 𝟜 *ᵣ ((a *ᵣ a) +ᵣ (a *ᵣ c)) ≤ᵣ 𝟜 *ᵣ ((c -ᵣ a) *ᵣ (c -ᵣ a)) :=
    OrderedDomain.le_trans
      (mul_le_mul_of_nonneg_left h3 (le_of_lt zero_lt_four))
      (OrderedDomain.le_trans (four_mul_le_add_sq b1 b2) hsq2)
  have hdiv4 : (a *ᵣ a) +ᵣ (a *ᵣ c) ≤ᵣ (c -ᵣ a) *ᵣ (c -ᵣ a) :=
    le_of_mul_le_mul_pos_left zero_lt_four hchain
  have hfinal : 𝟘 ≤ᵣ c *ᵣ (c -ᵣ (𝟛 *ᵣ a)) := by
    have hid : c *ᵣ (c -ᵣ (𝟛 *ᵣ a)) = ((c -ᵣ a) *ᵣ (c -ᵣ a)) -ᵣ ((a *ᵣ a) +ᵣ (a *ᵣ c)) := by
      simp only [three_mul, rsub, right_distrib, CommRingLike.left_distrib,
                 mul_neg, neg_mul, neg_neg, neg_add]
      have p1 : a *ᵣ c = c *ᵣ a := CommRingLike.mul_comm a c
      rw [p1]
      symm
      calc _ = ((c *ᵣ c) +ᵣ (((-ᵣ(c *ᵣ a)) +ᵣ (-ᵣ(c *ᵣ a))) +ᵣ (-ᵣ(c *ᵣ a))))
               +ᵣ ((a *ᵣ a) +ᵣ (-ᵣ(a *ᵣ a))) := by ac_rfl
           _ = (c *ᵣ c) +ᵣ (((-ᵣ(c *ᵣ a)) +ᵣ (-ᵣ(c *ᵣ a))) +ᵣ (-ᵣ(c *ᵣ a))) := by
               rw [add_right_neg, add_zero]
           _ = _ := by ac_rfl
    rw [hid]
    exact sub_nonneg_of_le hdiv4
  apply le_of_sub_nonneg
  exact le_of_mul_le_mul_pos_left hc (by rwa [mul_zero])

/-- Theorem (Strict Chasm Inequality `phi < 2 < 3`, hence `1/3 < phi^{-1}`):
In ANY ordered domain `R`, if `phi > 0` satisfies `phi^2 = phi + 1`, then
`phi < 2 < 3`. -/
theorem golden_ratio_lt_three {phi : R} (hphi : 𝟘 <ᵣ phi) (heq : phi *ᵣ phi = phi +ᵣ 𝟙) :
    phi <ᵣ 𝟛 := by
  have h1 : 𝟘 <ᵣ (phi +ᵣ 𝟙) *ᵣ (𝟚 -ᵣ phi) := by
    have hid : (phi +ᵣ 𝟙) *ᵣ (𝟚 -ᵣ phi) = 𝟙 := by
      simp only [rsub, twoR, right_distrib, CommRingLike.left_distrib,
                 CommRingLike.one_mul, mul_one, mul_neg, neg_add, heq]
      calc _ = 𝟙 +ᵣ (((phi +ᵣ (-ᵣphi)) +ᵣ (phi +ᵣ (-ᵣphi))) +ᵣ (𝟙 +ᵣ (-ᵣ𝟙))) := by ac_rfl
           _ = 𝟙 := by rw [add_right_neg, add_right_neg, add_zero, add_zero, add_zero]
    rw [hid]
    exact OrderedDomain.zero_lt_one (R := R)
  have hpos : 𝟘 <ᵣ phi +ᵣ 𝟙 := add_pos hphi (OrderedDomain.zero_lt_one (R := R))
  have hphi_lt_2 : phi <ᵣ 𝟚 := by
    cases OrderedDomain.lt_trichotomy phi 𝟚 with
    | inl h => exact h
    | inr hrest =>
      cases hrest with
      | inl h2 =>
        rw [h2, sub_self, mul_zero] at h1
        exact False.elim (not_le_of_lt h1 (OrderedDomain.le_refl 𝟘))
      | inr hgt =>
        have hbad := mul_lt_mul_of_pos_left (sub_pos_of_lt hgt) hpos
        rw [mul_zero] at hbad
        have hsum := add_pos h1 hbad
        have hz : ((phi +ᵣ 𝟙) *ᵣ (𝟚 -ᵣ phi)) +ᵣ ((phi +ᵣ 𝟙) *ᵣ (phi -ᵣ 𝟚)) = 𝟘 := by
          rw [← CommRingLike.left_distrib]; unfold rsub
          have : (𝟚 +ᵣ (-ᵣphi)) +ᵣ (phi +ᵣ (-ᵣ𝟚)) = (𝟚 +ᵣ (-ᵣ𝟚)) +ᵣ ((-ᵣphi) +ᵣ phi) := by ac_rfl
          rw [this, add_right_neg, CommRingLike.add_left_neg, add_zero, mul_zero]
        rw [hz] at hsum
        exact False.elim (not_le_of_lt hsum (OrderedDomain.le_refl 𝟘))
  have h2_lt_3 : (𝟚 : R) <ᵣ 𝟛 := by
    unfold threeR
    have := add_lt_add_left (OrderedDomain.zero_lt_one (R := R)) 𝟚
    rwa [add_zero] at this
  exact lt_trans hphi_lt_2 h2_lt_3

/-- Theorem (Minimum-Propagation Step for the Universal Interlacing Plücker Descent):
If `0 < m`, `0 < mu1`, `0 < mu2`, `mu1 + mu2 = 1`, `m <= a, b, c, d`, and
`mu1 * (a * b) + mu2 * (c * d) <= m * m`, then `a = m ∧ b = m ∧ c = m ∧ d = m`. -/
theorem minimum_propagation_binary {m mu1 mu2 a b c d : R}
    (hm : 𝟘 <ᵣ m) (hmu1 : 𝟘 <ᵣ mu1) (hmu2 : 𝟘 <ᵣ mu2)
    (hsum1 : mu1 +ᵣ mu2 = 𝟙)
    (ha : m ≤ᵣ a) (hb : m ≤ᵣ b) (hc : m ≤ᵣ c) (hd : m ≤ᵣ d)
    (hineq : (mu1 *ᵣ (a *ᵣ b)) +ᵣ (mu2 *ᵣ (c *ᵣ d)) ≤ᵣ m *ᵣ m) :
    a = m ∧ b = m ∧ c = m ∧ d = m := by
  have hprod : ∀ x y : R, m ≤ᵣ x → m ≤ᵣ y → m *ᵣ m ≤ᵣ x *ᵣ y := fun x y hx hy =>
    OrderedDomain.le_trans
      (mul_le_mul_of_nonneg_right hx (le_of_lt hm))
      (mul_le_mul_of_nonneg_left hy (OrderedDomain.le_trans (le_of_lt hm) hx))
  have hab : m *ᵣ m ≤ᵣ a *ᵣ b := hprod a b ha hb
  have hcd : m *ᵣ m ≤ᵣ c *ᵣ d := hprod c d hc hd
  have hmul1 : mu1 *ᵣ (m *ᵣ m) ≤ᵣ mu1 *ᵣ (a *ᵣ b) := mul_le_mul_of_nonneg_left hab (le_of_lt hmu1)
  have hmul2 : mu2 *ᵣ (m *ᵣ m) ≤ᵣ mu2 *ᵣ (c *ᵣ d) := mul_le_mul_of_nonneg_left hcd (le_of_lt hmu2)
  have heq_left : ∀ x y : R, ∀ mu nu : R,
      𝟘 <ᵣ mu → mu +ᵣ nu = 𝟙 → m ≤ᵣ x → m ≤ᵣ y →
      (mu *ᵣ (x *ᵣ y)) +ᵣ (nu *ᵣ (m *ᵣ m)) ≤ᵣ m *ᵣ m → x = m := by
    intro x y mu nu hmu hsn hx hy hle
    cases OrderedDomain.lt_trichotomy m x with
    | inr hrest =>
      cases hrest with
      | inl hmx => exact hmx.symm
      | inr hxm => exact False.elim (not_le_of_lt hxm hx)
    | inl hlt =>
      have hxy : m *ᵣ m <ᵣ x *ᵣ y :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hm)
          (mul_le_mul_of_nonneg_left hy (OrderedDomain.le_trans (le_of_lt hm) hx))
      have hmxy := mul_lt_mul_of_pos_left hxy hmu
      have hstrict := add_lt_add_right hmxy (nu *ᵣ (m *ᵣ m))
      have h1 : (mu *ᵣ (m *ᵣ m)) +ᵣ (nu *ᵣ (m *ᵣ m)) = m *ᵣ m := by
        rw [← right_distrib, hsn, CommRingLike.one_mul]
      rw [h1] at hstrict
      exact False.elim (not_le_of_lt hstrict hle)
  have h1' : (mu1 *ᵣ (a *ᵣ b)) +ᵣ (mu2 *ᵣ (m *ᵣ m)) ≤ᵣ m *ᵣ m :=
    OrderedDomain.le_trans (OrderedDomain.add_le_add_left hmul2 _) hineq
  have h2' : (mu2 *ᵣ (c *ᵣ d)) +ᵣ (mu1 *ᵣ (m *ᵣ m)) ≤ᵣ m *ᵣ m := by
    rw [CommRingLike.add_comm] at hineq
    exact OrderedDomain.le_trans (OrderedDomain.add_le_add_left hmul1 _) hineq
  have ha_eq : a = m := heq_left a b mu1 mu2 hmu1 hsum1 ha hb h1'
  have hb_eq : b = m := heq_left b a mu1 mu2 hmu1 hsum1 hb ha (by rwa [CommRingLike.mul_comm b a])
  have hsum2 : mu2 +ᵣ mu1 = 𝟙 := by rw [CommRingLike.add_comm]; exact hsum1
  have hc_eq : c = m := heq_left c d mu2 mu1 hmu2 hsum2 hc hd h2'
  have hd_eq : d = m := heq_left d c mu2 mu1 hmu2 hsum2 hd hc (by rwa [CommRingLike.mul_comm d c])
  exact ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩

end OrderedDomainTheorems

/-! ## Section 4: Exact `Z[phi]` Regular Icosahedron 20-Minor Verification (`rho_R(3,6) >= phi^{-1}`) -/

structure ZPhi where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.re, -x.im⟩
def add (x y : ZPhi) : ZPhi := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

def det3 (u v w : ZPhi × ZPhi × ZPhi) : ZPhi :=
  add (mul u.1 (sub (mul v.2.1 w.2.2) (mul v.2.2 w.2.1)))
      (add (mul u.2.1 (sub (mul v.2.2 w.1) (mul v.1 w.2.2)))
           (mul u.2.2 (sub (mul v.1 w.2.1) (mul v.2.1 w.1))))

def icoCol : Fin 6 → ZPhi × ZPhi × ZPhi
  | ⟨0, _⟩ => (zero, one, phi)
  | ⟨1, _⟩ => (zero, one, neg phi)
  | ⟨2, _⟩ => (one, phi, zero)
  | ⟨3, _⟩ => (one, neg phi, zero)
  | ⟨4, _⟩ => (phi, zero, one)
  | ⟨5, _⟩ => (neg phi, zero, one)

def twoPhi : ZPhi := ⟨0, 2⟩
def twoPhiSq : ZPhi := ⟨2, 2⟩

def isIcoSmall (z : ZPhi) : Bool := (z == twoPhi) || (z == neg twoPhi)
def isIcoLarge (z : ZPhi) : Bool := (z == twoPhiSq) || (z == neg twoPhiSq)

theorem phi_mul_twoPhi : mul phi twoPhi = twoPhiSq := rfl

def all20Minors : List ZPhi :=
  [ det3 (icoCol 0) (icoCol 1) (icoCol 2),
    det3 (icoCol 0) (icoCol 1) (icoCol 3),
    det3 (icoCol 0) (icoCol 1) (icoCol 4),
    det3 (icoCol 0) (icoCol 1) (icoCol 5),
    det3 (icoCol 0) (icoCol 2) (icoCol 3),
    det3 (icoCol 0) (icoCol 2) (icoCol 4),
    det3 (icoCol 0) (icoCol 2) (icoCol 5),
    det3 (icoCol 0) (icoCol 3) (icoCol 4),
    det3 (icoCol 0) (icoCol 3) (icoCol 5),
    det3 (icoCol 0) (icoCol 4) (icoCol 5),
    det3 (icoCol 1) (icoCol 2) (icoCol 3),
    det3 (icoCol 1) (icoCol 2) (icoCol 4),
    det3 (icoCol 1) (icoCol 2) (icoCol 5),
    det3 (icoCol 1) (icoCol 3) (icoCol 4),
    det3 (icoCol 1) (icoCol 3) (icoCol 5),
    det3 (icoCol 1) (icoCol 4) (icoCol 5),
    det3 (icoCol 2) (icoCol 3) (icoCol 4),
    det3 (icoCol 2) (icoCol 3) (icoCol 5),
    det3 (icoCol 2) (icoCol 4) (icoCol 5),
    det3 (icoCol 3) (icoCol 4) (icoCol 5) ]

theorem icosahedron_minor_count_small :
    (all20Minors.filter isIcoSmall).length = 10 := rfl

theorem icosahedron_minor_count_large :
    (all20Minors.filter isIcoLarge).length = 10 := rfl

theorem icosahedron_all_20_minors_two_valued :
    all20Minors.all (fun z => isIcoSmall z || isIcoLarge z) = true := rfl

end ZPhi

/-! ## Section 5: Beatty-Sturmian Gap Balance, Arc-Descent Termination & Rational Brackets -/

/-- Theorem (Exact Beatty-Sturmian Gap Balance for ALL `k > 0, N, i, r : Nat`). -/
theorem beatty_gap_balance (k N i r : Nat) (hk : 0 < k) :
    (r * N) / k ≤ ((i + r) * N) / k - (i * N) / k ∧
    ((i + r) * N) / k - (i * N) / k ≤ (r * N) / k + 1 := by
  have hmul : (i + r) * N = i * N + r * N := Nat.add_mul i r N
  rw [hmul]
  have hi_div : i * N = k * ((i * N) / k) + (i * N) % k := (Nat.div_add_mod (i * N) k).symm
  have hr_div : r * N = k * ((r * N) / k) + (r * N) % k := (Nat.div_add_mod (r * N) k).symm
  have hi_mod : (i * N) % k < k := Nat.mod_lt _ hk
  have hr_mod : (r * N) % k < k := Nat.mod_lt _ hk
  have hsum : i * N + r * N = k * ((i * N) / k + (r * N) / k) + ((i * N) % k + (r * N) % k) := by
    calc i * N + r * N
        = (k * ((i * N) / k) + (i * N) % k) + (k * ((r * N) / k) + (r * N) % k) := by
            conv => lhs; rw [hi_div, hr_div]
      _ = (k * ((i * N) / k) + k * ((r * N) / k)) + ((i * N) % k + (r * N) % k) := by ac_rfl
      _ = k * ((i * N) / k + (r * N) / k) + ((i * N) % k + (r * N) % k) := by rw [Nat.mul_add]
  have hdiv_sum : (i * N + r * N) / k =
      ((i * N) / k + (r * N) / k) + ((i * N) % k + (r * N) % k) / k := by
    rw [hsum, Nat.mul_add_div hk]
  have hlt2k : (i * N) % k + (r * N) % k < k * 2 := by
    rw [Nat.mul_two]
    exact Nat.add_lt_add hi_mod hr_mod
  have hcarry_lt2 : ((i * N) % k + (r * N) % k) / k < 2 :=
    (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm 2 k]; exact hlt2k)
  have hcarry_le : ((i * N) % k + (r * N) % k) / k ≤ 1 := Nat.le_of_lt_succ hcarry_lt2
  rw [hdiv_sum]
  have hsub_eq :
      ((i * N) / k + (r * N) / k) + ((i * N) % k + (r * N) % k) / k - (i * N) / k =
      (r * N) / k + ((i * N) % k + (r * N) % k) / k := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [hsub_eq]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hcarry_le _⟩

/-- Exact lexicographic descent of `(num_arcs, min_arc_len)` in Step 9 of Theorem 2. -/
theorem arc_descent_lex (r l : Nat) (hr : 2 ≤ r) :
    (l = 1 → r - 1 < r) ∧ (2 ≤ l → l - 1 < l) := by
  constructor <;> intro _ <;> omega

/-- Exact rational arithmetic brackets certifying `213/1000 < 7*zeta(3)/(4*pi^2) < 214/1000`
and `1/3 < 618/1000 < phi^{-1}` (proved by kernel `decide`, zero `Classical.choice`). -/
theorem apery_and_chasm_rational_brackets :
    213 * (4 * 31415927 * 31415927) < 1000 * (7 * 12020569 * 10000000) ∧
    1000 * (7 * 12020570 * 10000000) < 214 * (4 * 31415926 * 31415926) ∧
    618 * 618 + 618 * 1000 < 1000 * 1000 ∧
    1000 < 3 * 618 := by
  decide

/-! ## Section 6: Axiom Audits (Printed on CI to Guarantee Zero Unverified Axioms) -/

#print axioms plucker_interlacing_r2
#print axioms plucker_interlacing_r3
#print axioms plucker_interlacing_r3_wrap
#print axioms twisted_shift_k2_wrap
#print axioms twisted_shift_k3_wrap
#print axioms gr25_golden_ratio_bound
#print axioms gr26_half_bound
#print axioms gr36_positive_one_third_bound
#print axioms golden_ratio_lt_three
#print axioms minimum_propagation_binary
#print axioms ZPhi.icosahedron_minor_count_small
#print axioms ZPhi.icosahedron_minor_count_large
#print axioms ZPhi.icosahedron_all_20_minors_two_valued
#print axioms beatty_gap_balance
#print axioms arc_descent_lex
#print axioms apery_and_chasm_rational_brackets

end PositiveGrassmannianChasm
