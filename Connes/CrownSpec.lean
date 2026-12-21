import Connes.SevenSpec
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Commute.Basic

/-! Three- and four-letter forms of the characteristic-19 presentation, CROWN.md.
The signed row is kept separate from the unsigned rows. -/
namespace MIPStar.ConnesCrown

open ConnesSeven

variable {G : Type*} [Group G]

/-- The twelve common rows. The tuple abbreviations make the signs and inverse
orientations unambiguous. The equations do not impose an order on t. -/
structure Core (a b c r t : G) : Prop where
  rb : r * b = b * r
  cd : c * ad r c = ad r c * c
  ab_a : ck a b * a = a * ck a b
  ab_b : ck a b * b = b * ck a b
  tp : t * ck t (ad r t) = ck t (ad r t) * t
  up : ad r t * ck t (ad r t) = ck t (ad r t) * ad r t
  qp : ck (ck (ad r t) (ad r⁻¹ t)) (ck t (ad r t)) = ad r t
  ta : t * a = a * t
  tb : t * b = b * t
  tc : t * c = c * t
  te : t * ad r⁻¹ c = ad r⁻¹ c * t
  move : ad t (ad r c) = ck (ck c a) (ck b (ad r c))

/-- The three extra constraints on the geometric tuple. -/
structure Geometry (a b c r t : G) : Prop extends Core a b c r t where
  a19 : a ^ 19 = 1
  r3 : r ^ 3 = 1
  ra : r * a = a * r

/-- The final word, prior to squaring. -/
def mark (a r t y : G) := ck (ad r (ad y (ad y a))) (ad t (y ^ 3))

/-- Unsigned rows 1 through 16 in crown4.tsv. -/
def Four (a r t y : G) : Prop :=
  Geometry a (ad y a) (ad y (ad y a)) r t ∧ Commute (y ^ 3) (r*a)

variable {a b c r t y s : G}

theorem split_a (h : Geometry a b c r t) : (r*a)^39 = a := by
  have k : Commute r a := h.ra
  rw [k.mul_pow, show 39 = 3*13 by decide, pow_mul r, h.r3, one_pow, one_mul,
      show 3*13 = 19*2+1 by decide, pow_succ, pow_mul, h.a19, one_pow, one_mul]

theorem split_r (h : Geometry a b c r t) : (r*a)^19 = r := by
  have k : Commute r a := h.ra
  rw [k.mul_pow, h.a19, mul_one, show 19 = 3*6+1 by decide, pow_succ, pow_mul,
    h.r3, one_pow, one_mul]

/-- The cube of y centralizes both factors, even if their orders are proper divisors. -/
theorem cube (h : Four a r t y) : Commute (y^3) a ∧ Commute (y^3) r := by
  have e := h.2.pow_right 39
  have f := h.2.pow_right 19
  rw [split_a h.1] at e
  rw [split_r h.1] at f
  exact ⟨e,f⟩

#print axioms cube

end MIPStar.ConnesCrown
