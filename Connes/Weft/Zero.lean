module

public import Connes.Sync.Raw

@[expose] public section
/-! Two full rows with the same two opposite labels must answer the same bit.
The overlap sum splits into one cancelling pair for each shared label. -/
namespace MIPStar.Connes.Weft
open Square
open Win hiding K size
noncomputable section
variable {G : Type} [Group G]

theorem opposite : ∀ (k : J) (a b : I), sign a k ≠ sign b k → ∀ p : K,
    let e := ends k p
    alice 1 b e.1 * alice 1 a e.1 + alice 1 b e.2 * alice 1 a e.2 = 0 := by
  decide

theorem halves {V : Type} [AddCommMonoid V] (f : I → V) (k : J) :
    ∑ i, f i = (f (ends k 0).1 + f (ends k 0).2) +
      (f (ends k 1).1 + f (ends k 1).2) := by
  rw [Fin.sum_univ_four]
  fin_cases k
  · exact add_assoc (f 0 + f 1) (f 2) (f 3)
  · change f 0 + f 1 + f 2 + f 3 = (f 1 + f 2) + (f 0 + f 3)
    rw [add_assoc (f 0) (f 1),add_comm (f 0),add_assoc]
  · change f 0 + f 1 + f 2 + f 3 = (f 0 + f 2) + (f 1 + f 3)
    rw [add_assoc (f 0) (f 1),add_comm (f 1) (f 2),← add_assoc (f 0),add_assoc]

attribute [local irreducible] effect in
theorem no_overlap {j : G} (hc : ∀ g : G, j*g = g*j) (v w : I → G)
    (k : J) (a b : I) (e : sign a k ≠ sign b k)
    (ok : ∀ p, v (ends k p).1 * (v (ends k p).2)⁻¹ =
      w (ends k p).1 * (w (ends k p).2)⁻¹) :
    effect .L v (Win.size 1) (alice 1 a)
      (effect .R w (Win.size 1) (alice 1 b) (state j)) = 0 := by
  rw [Sync.rescale,_root_.smul_apply,map_smul]
  apply smul_eq_zero_of_right
  apply effect_zero hc
  intro t
  have key (p : K) :
      (v (ends k p).2)⁻¹ * w (ends k p).2 = (v (ends k p).1)⁻¹ * w (ends k p).1 := by
    simpa only [Bool.false_eq_true,ite_false,one_mul] using edge_identity hc false
      ((ok p).trans (one_mul _).symm)
  have step (p : K) :
      ((alice 1 b (ends k p).1 : ℂ) * alice 1 a (ends k p).1) •
          token j t ((v (ends k p).1)⁻¹ * w (ends k p).1 * (w t)⁻¹) +
      ((alice 1 b (ends k p).2 : ℂ) * alice 1 a (ends k p).2) •
          token j t ((v (ends k p).2)⁻¹ * w (ends k p).2 * (w t)⁻¹) = 0 := by
    have r : (alice 1 b (ends k p).1 : ℂ) * alice 1 a (ends k p).1 +
        (alice 1 b (ends k p).2 : ℂ) * alice 1 a (ends k p).2 = 0 := by
      exact_mod_cast opposite k a b e p
    rw [key,← add_smul,r,zero_smul]
  rw [halves _ k,step,step,zero_add]

#print axioms no_overlap
end
end MIPStar.Connes.Weft
