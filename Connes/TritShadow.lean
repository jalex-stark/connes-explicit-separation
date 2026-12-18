module

public import Connes.TritGame
public import Connes.Win.Main

@[expose] public section
/-! TRIT §5. Alice can also measure a copy of Bob's column. Their
labels agree on the state. Reading just a physical side remains consistent
even if the potentials on that matching have changed. -/
namespace MIPStar.Connes.Trit

open Square
open Win hiding K size
noncomputable section

theorem endpoint : ∀ m p q a b i, p ≠ q → edgeVec m p a i * edgeVec m q b i = 0 := by
  decide

theorem dot : ∀ p m a b, a ≠ b →
    bob p m b 0 * bob p m a 0 + bob p m b 1 * bob p m a 1 +
      bob p m b 2 * bob p m a 2 + bob p m b 3 * bob p m a 3 = 0 := by
  decide

variable {G : Type} [Group G] {j : G} (hc : ∀ t : G, j*t = t*j)
include hc

attribute [local irreducible] effect in
theorem copy_zero (v : I → G) (c : Option J) (m : J) (a b : I) (h : a ≠ b) :
    effect .L v 2 (bob c m a) (effect .R v 2 (bob c m b) (state j)) = 0 := by
  apply effect_zero hc
  intro t
  simp only [inv_mul_cancel,one_mul,← Finset.sum_smul]
  have g : ∑ i, ((bob c m b i : ℂ) * bob c m a i) = 0 := by
    rw [Fin.sum_univ_four]
    exact_mod_cast dot c m a b h
  rw [g,zero_smul]

attribute [local irreducible] effect in
theorem side_zero (v w : I → G) (c e : Option J) (m : J) (a b : I)
    (h : side c a ≠ side e b) :
    effect .L v 2 (bob c m a) (effect .R w 2 (bob e m b) (state j)) = 0 := by
  apply effect_zero hc
  intro t
  apply Finset.sum_eq_zero
  intro i _
  have z : (bob e m b i : ℂ) * bob c m a i = 0 := by
    unfold bob
    exact_mod_cast endpoint m _ _ b a i h.symm
  rw [z,zero_smul]

#print axioms copy_zero
#print axioms side_zero

end
end MIPStar.Connes.Trit
