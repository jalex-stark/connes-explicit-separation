import Connes.PinBalance.Distance
import Connes.PinSide.FiniteItem

/-! The decoded measurement and both comparison estimates are independent of the row orientation. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore
open PinSide

variable {l w : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (S : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ) (hS : S.IsProjective)
variable (s : Scheme l w)

variable [NeZero l] (e : Fin l → Fin w) (left : Fin l → Bool) (g : Fin l → Pin w)

theorem pick (hs : Ready s) : ∃ u : Fin l → Pin w,
    ∀ i, ∀ t ∈ (s i).tests, prox S.toCo s left i (u i) ≤ prox S.toCo s left i t := by
  have h (i : Fin l) : ∃ z : Pin w, ∀ t ∈ (s i).tests,
      prox S.toCo s left i z ≤ prox S.toCo s left i t := by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (hs.present i)
    obtain ⟨x,_,k⟩ := Finset.exists_min_image ((s i).tests.toFinset)
      (prox S.toCo s left i) ⟨t,List.mem_toFinset.mpr ht⟩
    exact ⟨x,fun u hu => k u (List.mem_toFinset.mpr hu)⟩
  exact Classical.skolem.mp h

set_option maxHeartbeats 1000000 in
theorem row_estimate (i : Fin l) (t : Pin w)
    (h : prox S.toCo s left i (g i) ≤ prox S.toCo s left i t) :
    primaryLoss s (restore S hS s g).corr i + secondaryLoss (restore S hS s g).corr i t ≤
      25 / 9 * (bill s e left S.corr (i,t) - 2) := by
  rw [restore,primary_loss,secondary_loss,← S.corr_toCo,use_tag]
  let A := S.toCo.alice (yes (s i).key) (s i).key.2
  let D := S.toCo.alice (yes (g i)) (g i).2
  let R := S.toCo.bob (yes (s i).key) (s i).key.2
  let C := S.toCo.bob (yes t) t.2
  let ψ := S.toCo.ψ
  have ha : Effect A := left_fx _ _ _
  have hd : Effect D := left_fx _ _ _
  have hr : Effect R := right_fx _ _ _
  have hc : Effect C := right_fx _ _ _
  change mismatch A R ψ + (pair (A*D*A) (1-C) ψ + pair (A*(1-D)*A) C ψ) ≤ _
  rw [together ha hd hc (left_id S hS _ _) (right_id S hS _ _)
    (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _)]
  have k := duality S.toCo s e left i t
  have a := triangle (D (A ψ)) (D (R ψ)) (token S.toCo left i) (A (C ψ))
  rw [← map_sub] at a
  unfold prox at h k
  linarith only [a,k,h,hd.shrink (A ψ - R ψ),consistency ha hr ψ,sq_nonneg ‖A ψ - R ψ‖]

#print axioms pick
#print axioms row_estimate
end MIPStar.Connes.PinBalance
