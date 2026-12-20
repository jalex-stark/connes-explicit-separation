import Connes.Dinur.Ticket
import Connes.Fold65Perfect

/-! An Alice-side box, with its two physical sides read from a gate.
Its column support and signed label suffice for all added comparisons. -/
namespace MIPStar.Connes.Dinur.Ticket
open Square Win Fold65 Crown
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem distinct : ∀ (m : J) (p q : K) (i : I), p ≠ q →
    edgeVec m p i (ends m q).1 = 0 ∧ edgeVec m p i (ends m q).2 = 0 := by
  decide +kernel

theorem cancel : ∀ (m : J) (p : K) (a b : I) (f : Bool),
    boxBit a ≠ (boxBit b ^^ f) →
    edgeVec m p a (ends m p).1 + Win.pm f * (Win.pm (sign b 1) * edgeVec m p a (ends m p).2) = 0 := by
  decide +kernel

variable {G : Type} [Group G] (s : Solution G)

def both (t : T) (p : K) :=
  points s (row t) (ends (col t) p).1 * (points s (row t) (ends (col t) p).2)⁻¹

attribute [local irreducible] effect

theorem disagree {j : G} (hj : j*j = 1) (hc : ∀ g, j*g = g*j)
    (m : J) (w z : K → G) (c : Option J) (a b : I)
    (h : side none a = side c b → ∃ f : Bool,
      w (side c b) = (if f then j else 1) * z (side c b) ∧
        boxBit a ≠ (boxBit b ^^ f)) :
    effect .L (boxPot m w) 2 (bob none m a)
      (effect .R (boxPot m z) 2 (bob c m b) (state j)) = 0 := by
  unfold bob
  by_cases hp : side none a = side c b
  · obtain ⟨f,hw,hb⟩ := h hp
    rw [hp]
    exact edge_zero hj hc _ _ _ _ _ _ _ f ((boxPot_edge m w _).trans hw)
      (cancel _ _ _ _ _ hb)
  · apply effect_zero hc
    intro i
    rw [sum_edge]
    obtain ⟨u,v⟩ := distinct m _ _ a hp
    simp only [u,v,Int.cast_zero,mul_zero,zero_smul,add_zero]

theorem release_zero (t : T) (y : Fin 45) (h : col t = table.color y)
    (a b : I) (bad : patch t y a b = false) :
    effect .L (boxPot (col t) (both s t)) 2 (bob none (col t) a)
      (effect .R (boxPot (table.color y) (labels s y)) 2
        (bob (table.col y) (table.color y) b) (state s.j)) = 0 := by
  rw [←h]
  apply disagree s.involution s.central
  intro same
  unfold patch at bad
  rw [same,beq_eq_false_iff_ne,release,release] at bad
  have eq := fits s (row t) (col t) (side (table.col y) b)
  cases he : table.slot (row t) (col t) (side (table.col y) b) with
  | none => simp [he] at bad
  | some z =>
    rcases z with ⟨z,f⟩
    by_cases hy : y = z
    · subst z
      rw [he] at eq
      exact ⟨f,eq,by simpa [he] using bad⟩
    · rw [he] at bad
      simp [hy] at bad

#print axioms disagree
#print axioms release_zero
end
end MIPStar.Connes.Dinur.Ticket
