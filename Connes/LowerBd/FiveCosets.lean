import Connes.LowerBd.FiveSigns

/-!
# Conditional averages

Averaging over the relabelings sending letter zero to the selected
position gives a conditional moment. Summing its five transposes removes
the condition, even if the choice was different for each reply.
-/

namespace MIPStar.LowerBd.Five
noncomputable section
open Finset

theorem perm_count : Fintype.card Perm = 120 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

theorem sign_count : Fintype.card Signs = 32 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  decide

/-- Sum over all relabelings which assign the distinguished label to i. -/
def condSum (i : J) (f : Perm → ℝ) := ∑ π : Perm, if π 0 = i then f π else 0

theorem cond_add (i : J) (f g : Perm → ℝ) :
    condSum i (fun π => f π + g π) = condSum i f + condSum i g := by
  rw [condSum, condSum, condSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro π _
  split
  · rfl
  · exact (zero_add _).symm

theorem cond_right (i : J) (f : Perm → ℝ) (ρ : Perm) (j : J) (hj : ρ j = 0) :
    condSum i (fun π => f (π*ρ)) = ∑ π : Perm, if π j = i then f π else 0 := by
  apply Fintype.sum_equiv (Equiv.mulRight ρ)
  intro π
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, hj]

theorem cond_cosets (i : J) (f : Perm → ℝ) :
    ∑ j : J, condSum i (fun π => f (π*Equiv.swap 0 j)) = ∑ π, f π := by
  simp only [cond_right i f _ _ (Equiv.swap_apply_right 0 _)]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  simp only [Equiv.apply_eq_iff_eq_symm_apply, sum_ite_eq', mem_univ, ite_true]

theorem cond_const (i : J) (c : ℝ) : condSum i (fun _ => c) = 24*c := by
  have h := cond_cosets i (fun _ => c)
  simp only [sum_const, card_univ, perm_count, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  linarith only [h]

theorem cond_abs (i : J) (f : Perm → ℝ) (c : ℝ) (hf : ∀ π, |f π| ≤ c) :
    |condSum i f| ≤ 24 * c := by
  rw [← cond_const i c]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro π _
  split
  · exact hf π
  · rw [abs_zero]

theorem law_sum {D : Type*} [Fintype D] (f : D → Word → ℝ)
    (h : ∀ d, Law (f d)) : Law (fun w => ∑ d, f d w) where
  erase a v w := sum_congr rfl fun d _ => (h d).erase a v w
  rev w := sum_congr rfl fun d _ => (h d).rev w
  head w := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun d _ => (h d).head w
  symm π hπ w := sum_congr rfl fun d _ => (h d).symm π hπ w

/-- Sum-of-squares positivity, closed under addition of moment functionals. -/
def Gram (m : Word → ℝ) : Prop := ∀ {α : Type} (p : List α) (w : α → Word) (c : α → ℤ),
  0 ≤ acc p fun i => acc p fun j => ((c i * c j : ℤ) : ℝ) * m ((w i).reverse ++ w j)

theorem gram_sum {D : Type*} [Fintype D] (f : D → Word → ℝ)
    (h : ∀ d, Gram (f d)) : Gram (fun w => ∑ d, f d w) := by
  intro α p w c
  simp only [mul_sum, acc_finset]
  exact sum_nonneg fun d _ => h d p w c

variable {V : Type*} [AddCommGroup V] (F : Form V) (X : Letters V) (v : V) (i : J)

/-- One term of the conditional moment, summed over the stabilizer. -/
def branch (w : Word) : ℝ := condSum i fun π => F.b v (act X (w.map π) v)

theorem branch_law (hs : Sym F X) (hv : X.op i v = -v) : Law (branch F X v i) where
  erase a v' w := by
    simp only [branch, List.map_append, List.map_cons, act_append, act, X.inv]
  rev w := by
    unfold branch
    apply congrArg (condSum i)
    funext π
    rw [List.map_reverse, ← hs.reverse, F.symm]
  head w := by
    unfold branch condSum
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro π _
    split
    · next e =>
        dsimp only
        rw [List.map_cons, act, e, ← hs i, hv, F.neg]
    · rw [neg_zero]
  symm ρ hρ w := by
    have e := cond_right i (fun π => F.b v (act X (w.map π) v)) ρ 0 hρ
    simp only [branch, List.map_map]
    exact e

theorem branch_gram (hs : Sym F X) : Gram (branch F X v i) := by
  unfold branch condSum
  apply gram_sum (fun (π : Perm) w =>
    if π 0 = i then F.b v (act X (w.map π) v) else 0)
  intro π α p w c
  by_cases he : π 0 = i
  · simp only [if_pos he]
    exact hs.gram v π p w c
  · simp [he, acc]

theorem branch_empty : branch F X v i [] = 24 * F.b v v := cond_const i _

theorem branch_abs (hs : Sym F X) (w : Word) :
    |branch F X v i w| ≤ branch F X v i [] := by
  rw [branch_empty]
  exact cond_abs i _ _ fun π => hs.bounded _ v

theorem branch_sum (w : Word) :
    ∑ j : J, branch F X v i (w.map (Equiv.swap 0 j)) =
      ∑ π : Perm, F.b v (act X (w.map π) v) := by
  simp only [branch, List.map_map]
  exact cond_cosets i (fun π => F.b v (act X (w.map π) v))

end
end MIPStar.LowerBd.Five
