module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Tactic.Group

@[expose] public section
/-! A small hypothesis on groups of unitaries. The deduction of this
particular hypothesis from the two commutant internalities is in
KAZHDAN.md, NORMALIZATION.md and SEVEN.md. All letters are arbitrary
group elements. No literal involution constraints on y or z are needed. -/
namespace MIPStar.ConnesSeven

variable {G : Type*} [Group G]

/-- Conjugation, with the acting letter first. -/
def ad (x y : G) := x * y * x⁻¹

/-- The word xyx⁻¹y⁻¹. -/
def ck (x y : G) := x * y * (y * x)⁻¹

theorem formula (x y : G) : ck x y = x * y * x⁻¹ * y⁻¹ := by
  rw [ck, mul_inv_rev, mul_assoc (x*y)]

/-- The first 29 words of seven.tsv, as equations.
The two extra coefficients are rcr⁻¹ and r⁻¹cr. The cyclic shears
are t, rtr⁻¹ and r⁻¹tr. -/
structure Data (a b c r t y : G) : Prop where
  a5 : a ^ 5 = 1
  b5 : b ^ 5 = 1
  c5 : c ^ 5 = 1
  abelian : c * ad r c = ad r c * c
  ab_a : ck a b * a = a * ck a b
  ab_b : ck a b * b = b * ck a b
  ca_a : ck c a * a = a * ck c a
  ca_c : ck c a * c = c * ck c a
  ca_d : ck c a * ad r c = ad r c * ck c a
  ca_e : ck c a * ad r⁻¹ c = ad r⁻¹ c * ck c a
  bc_b : ck b c * b = b * ck b c
  bc_c : ck b c * c = c * ck b c
  bc_d : ck b c * ad r c = ad r c * ck b c
  bc_e : ck b c * ad r⁻¹ c = ad r⁻¹ c * ck b c
  r3 : r ^ 3 = 1
  tp : t * ck t (ad r t) = ck t (ad r t) * t
  up : ad r t * ck t (ad r t) = ck t (ad r t) * ad r t
  qp : ck (ck (ad r t) (ad r⁻¹ t)) (ck t (ad r t)) = ad r t
  ra : r * a = a * r
  rb : r * b = b * r
  ta : t * a = a * t
  tb : t * b = b * t
  tc : t * c = c * t
  te : t * ad r⁻¹ c = ad r⁻¹ c * t
  move : ad t (ad r c) = ck (ck c a) (ck b (ad r c))
  ya : y * a = a * y
  yb : y * b = b * y
  yc : y * c = c * y
  yr : y * r = r * y

/-- A single commutator consequence on a group, used on matrix products. -/
def Normalization (G : Type*) [Group G] : Prop :=
  ∀ a b c r t y : G, Data a b c r t y → ck (ad r c) (ad t y) = 1

/-- The order-five constraint as three products. -/
theorem fifth {a b c : G} (h : a*a = b) (k : b*b = c) (l : c*a = 1) : a^5 = 1 := by
  rw [← k, ← h] at l
  simpa only [← pow_two, ← pow_mul, ← pow_succ] using! l

/-- Two products recover a conjugate. -/
theorem by_ad {a b c d : G} (h : a*b = d) (k : c*a = d) : c = ad a b := by
  rw [ad, h, ← k, mul_inv_cancel_right]

/-- Two products recover conjugation by the inverse. -/
theorem by_rev {a b c d : G} (h : b*a = d) (k : a*c = d) : c = ad a⁻¹ b := by
  rw [ad, inv_inv, mul_assoc, h, ← k, inv_mul_cancel_left]

/-- Three products recover a commutator. -/
theorem by_ck {a b c d e : G} (h : a*b = d) (k : b*a = e) (l : c*e = d) :
    c = ck a b := by rw [ck, h, k, ← l, mul_inv_cancel_right]

end MIPStar.ConnesSeven
