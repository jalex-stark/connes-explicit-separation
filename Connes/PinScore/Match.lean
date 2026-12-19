import Connes.PinScore.Forced

/-! The key event equals the sum of the first two branch vectors. -/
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

variable (hc : ∀ x i j, i ≠ j → S.corr (event x i) (event x j) true true = 0)
    (hz : ∀ x, ∑ i, S.corr (event x i) (event x i) true true = 1)

variable (s : Scheme l w)
    (hd : ∀ x y i b, (spec s).played.w x y ≠ 0 → (spec s).played.V x y i b = false →
      S.corr (event x i) (.inl y) true ((bits rfl).symm b) = 0)

theorem blocked : (∀ k : K, primary k 0 (opp k) = false) ∧
    (∀ k : K, primary k 1 (opp k) = false) ∧ (∀ k : K, primary k 2 k = false) ∧
    (∀ k : K, secondary k 0 (opp k) = false) ∧ (∀ k : K, secondary k 1 k = false) :=
  by decide

include hs hd

theorem key_zero (i : Fin l) : dprod (branch S i 0) (pin S (s i).key) = prob S i 0 :=
  force S hs s hd (first s i) (a := 0) (b := (s i).key.2) (blocked.1 _)

theorem tag_zero (i : Fin l) {t : Pin w} (ht : t ∈ (s i).tests) :
    dprod (branch S i 0) (pin S t) = prob S i 0 :=
  force S hs s hd (next_test s i ht) (a := 0) (b := t.2) (blocked.2.2.2.1 _)

include hc hz

theorem split_key (i : Fin l) : branch S i 0 + branch S i 1 = pin S (s i).key := by
  apply align _ _ _ _ S.ψ (pin_self S hs _) (whole S hs hc hz i)
  · rw [branches S hs hc,if_pos rfl,key_zero S hs s hd]
  · rw [branches S hs hc,if_pos rfl]
    exact (force S hs s hd (first s i) (a := 1) (b := (s i).key.2) (blocked.2.1 _)).symm
  · exact exclude S s hd (first s i) (a := 2) (b := (s i).key.2) (blocked.2.2.1 _)
  · rw [branches S hs hc, if_neg (by decide)]

theorem pivot (i : Fin l) {t : Pin w} (ht : t ∈ (s i).tests) :
    dprod (pin S (s i).key) (pin S t) = prob S i 0 := by
  rw [← split_key S hs hc hz s hd,dot_add,tag_zero S hs s hd i ht]
  exact add_eq_left.mpr
    (exclude S s hd (next_test s i ht) (a := 1) (b := t.2) (blocked.2.2.2.2 _))

#print axioms split_key
#print axioms pivot
end MIPStar.Connes.PinScore
