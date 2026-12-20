import Connes.GapFormal.WeightedTop
import Mathlib.Algebra.Order.Rearrangement

/-! Dinur/paper/costdirections.tex. Strict rearrangement identifies
the unique maximum-weight term even when the field has characteristic two. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Adjacent
namespace Block
variable {n : ℕ} (l : Fin n ↪o Fin 18)

variable (h : Separated l)

include h in
/-- Strict rearrangement lowers the weighted sum for every nonidentity permutation
(sec:directions). -/
lemma crossing (σ : Equiv.Perm (Fin n)) (e : σ ≠ 1) :
    ∑ i, (σ i).val * shift l i < ∑ i, i.val * shift l i := by
  have v : Monotone (fun i : Fin n => i.val) := fun _ _ t => t
  apply ((v.monovary (increasing l h).monotone).sum_comp_perm_mul_lt_sum_mul_iff
    (σ:=σ)).mpr
  intro m
  have q : StrictMono σ := by
    intro i j t
    exact lt_of_le_of_ne (Fin.le_def.mpr (m (increasing l h t))) (σ.injective.ne t.ne)
  apply e
  ext i
  exact congrArg Fin.val (le_antisymm (q.le_id i) (q.id_le i))

/-- Sum of squared entry indices in one determinant term (sec:directions). -/
def score (σ : Equiv.Perm (Fin n)) := ∑ i, (index l h (σ i) i).val^2

/-- Expand the permutation weight to isolate the rearrangement term (sec:directions). -/
lemma score_eq (σ : Equiv.Perm (Fin n)) : score l h σ =
    ((∑ i : Fin n, i.val^2)+2*(∑ i, (σ i).val * shift l i))+(∑ i, (shift l i)^2) := by
  simp only [score,index,add_sq,mul_assoc,sum_add_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun i => i.val^2)]

/-- The diagonal term uniquely maximizes the squared-index weight (sec:directions). -/
theorem unique (σ : Equiv.Perm (Fin n)) (e : σ ≠ 1) :
    score l h σ < ∑ i, (l i).val^2 := by
  have t : (∑ i, (l i).val^2) = score l h 1 := by
    simp only [score,Equiv.Perm.one_apply,diagonal]
  rw [t,score_eq,score_eq]
  simp only [Equiv.Perm.one_apply]
  exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (crossing l h σ e) (by decide)) _) _

end Block
#print axioms Block.crossing
#print axioms Block.unique
end MIPStar.GapFormal.ScalePrice.Codes
