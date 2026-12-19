import Connes.EventScore.Marginal

/-! The two copies of a synchronous measurement coincide on the state. -/
namespace MIPStar.Connes.SyncScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore (dprod dprod_swap dprod_self)
open EventScore (corr_l corr_r corr_dot alice_norm bob_norm)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {Q A : Type} [Fintype Q] [Fintype A] (S : CoStrategy Q Q A A H)
  (h : ∀ q a b, a ≠ b → S.corr q q a b = 0)

include h

theorem agree (q : Q) (a : A) : S.alice q a S.ψ = S.bob q a S.ψ := by
  have l : dprod (S.alice q a S.ψ) S.ψ = S.corr q q a a := by
    rw [← corr_l S q q a]
    exact Finset.sum_eq_single a (fun i _ hi => h _ _ _ (Ne.symm hi)) (by simp)
  have r : dprod S.ψ (S.bob q a S.ψ) = S.corr q q a a := by
    rw [← corr_r S q q a]
    exact Finset.sum_eq_single a (fun i _ hi => h _ _ _ hi) (by simp)
  let u := S.alice q a S.ψ
  let v := S.bob q a S.ψ
  have t := dprod_self (u-v)
  simp only [dprod,inner_sub_left,inner_sub_right,Complex.sub_re] at t
  have w : ‖u-v‖^2 ≤ 0 := by
    linarith! only [t,l,r,dprod_self u,dprod_self v,dprod_swap u v,corr_dot S q q a a,
      alice_norm S q a,bob_norm S q a]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-v)] : ‖u-v‖ = 0))

theorem symmetry (q y : Q) (a b : A) : S.corr q y a b = S.corr y q b a := by
  rw [corr_dot S,corr_dot S,agree S h q a,agree S h y b,dprod_swap]

#print axioms agree
#print axioms symmetry
end MIPStar.Connes.SyncScore
