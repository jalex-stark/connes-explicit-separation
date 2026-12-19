import Connes.PinScore.Orthogonal
import Connes.PinScore.Reduce

/-! The three event vectors form an exact partition on the honest state. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open EventScore (Right corr_dot corr_l corr_r)
open BinaryScore (bits dprod dprod_swap)
open SyncScore (event Model agree symmetry)

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Right (Fin l) (Fin w) J) (Right (Fin l) (Fin w) J) Bool Bool H)
    (hs : ∀ z a b, a ≠ b → S.corr z z a b = 0)

noncomputable def branch (i : Fin l) (a : J) := S.alice (event i a) true S.ψ
noncomputable def pin (k : Pin w) := S.bob (.inl k.1) ((bits rfl).symm k.2) S.ψ
noncomputable def prob (i : Fin l) (a : J) := S.corr (event i a) (event i a) true true

variable (hc : ∀ x i j, i ≠ j → S.corr (event x i) (event x j) true true = 0)
    (hz : ∀ x, ∑ i, S.corr (event x i) (event x i) true true = 1)

include hs

theorem sum_prob (i : Fin l) (a : J) : dprod (branch S i a) S.ψ = prob S i a := by
  unfold branch prob
  rw [← corr_l S _ (event i a), Fintype.sum_bool,hs _ true false (by decide),add_zero]

theorem pin_self (k : Pin w) : dprod (pin S k) (pin S k) = dprod S.ψ (pin S k) := by
  unfold pin
  rw [← corr_r S (.inl k.1)]
  rw [Finset.sum_eq_single ((bits rfl).symm k.2) (fun i _ hi => hs _ _ _ hi) (by simp),
    corr_dot,agree S hs]

include hc

theorem branches (i : Fin l) (a b : J) :
    dprod (branch S i a) (branch S i b) = if a=b then prob S i a else 0 := by
  unfold branch
  rw [agree S hs (event i b),← corr_dot]
  split
  · subst b; rfl
  · exact hc _ _ _ ‹_›

include hz

theorem whole (i : Fin l) : branch S i 0 + (branch S i 1 + branch S i 2) = S.ψ := by
  have h := partition (branch S i) (prob S i) S.ψ S.norm_ψ
    (branches S hs hc i) (sum_prob S hs i) (hz i)
  rw [Fin.sum_univ_succ,Fin.sum_univ_two] at h
  exact h

#print axioms sum_prob
#print axioms pin_self
#print axioms branches
#print axioms whole
end MIPStar.Connes.PinScore
