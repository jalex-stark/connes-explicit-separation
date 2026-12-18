module

public import Connes.SevenSpec
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.Commute.Basic

@[expose] public section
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

/-- Unsigned rows 1 through 14 in crown3.tsv. -/
def Three (s t y : G) : Prop :=
  s^57 = 1 ∧ Commute (y^3) s ∧
    Core (s^3) (ad y (s^3)) (ad y (ad y (s^3))) (s^19) t

variable {a b c r t y s : G}

/-- Powers 3 and 19 separate the two pieces of s. -/
theorem separate (h : Three s t y) : Four (s^3) (s^19) t y := by
  refine ⟨⟨h.2.2, ?_, ?_, ?_⟩, (h.2.1.pow_right 19).mul_right (h.2.1.pow_right 3)⟩
  · rw [← pow_mul]; exact h.1
  · rw [← pow_mul]; exact h.1
  · exact ((Commute.refl s).pow_pow 19 3).eq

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

/-- The converse change of generators. -/
theorem combine (h : Four a r t y) :
    Three (r*a^13) t y ∧ (r*a^13)^3 = a ∧ (r*a^13)^19 = r := by
  have k : Commute r a := h.1.ra
  have ha : (r*a^13)^3 = a := by
    rw [(k.pow_right 13).mul_pow, h.1.r3, one_mul, ← pow_mul,
      show 13*3 = 19*2+1 by decide, pow_succ, pow_mul, h.1.a19, one_pow, one_mul]
  have hr : (r*a^13)^19 = r := by
    rw [(k.pow_right 13).mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, h.1.a19, one_pow,
      mul_one, show 19 = 3*6+1 by decide, pow_succ, pow_mul, h.1.r3, one_pow, one_mul]
  refine ⟨⟨?_, (cube h).2.mul_right ((cube h).1.pow_right 13), ?_⟩, ha, hr⟩
  · rw [show 57 = 3*19 by decide, pow_mul, ha, h.1.a19]
  · rw [ha, hr]
    exact h.1.toCore

/-- The signed version is preserved in either direction. -/
theorem signed (j : G) :
    (∃ a r t y : G, Four a r t y ∧ mark a r t y ^ 2 = j) ↔
    ∃ s t y : G, Three s t y ∧ mark (s^3) (s^19) t y ^ 2 = j := by
  constructor
  · rintro ⟨a,r,t,y,h,e⟩
    obtain ⟨hs,ha,hr⟩ := combine h
    exact ⟨_,t,y,hs,by rw [ha,hr,e]⟩
  · rintro ⟨s,t,y,h,e⟩
    exact ⟨_,_,t,y,separate h,e⟩

#print axioms separate
#print axioms cube
#print axioms signed

end MIPStar.ConnesCrown
