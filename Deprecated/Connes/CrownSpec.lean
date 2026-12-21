import Connes.CrownSpec
import Deprecated.Connes.SevenSpec

/-! Declarations formerly in `Connes.CrownSpec` that no main theorem uses. -/

/-! Three- and four-letter forms of the characteristic-19 presentation, CROWN.md.
The signed row is kept separate from the unsigned rows. -/
namespace MIPStar.ConnesCrown

open ConnesSeven

variable {G : Type*} [Group G]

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
#print axioms signed

end MIPStar.ConnesCrown
