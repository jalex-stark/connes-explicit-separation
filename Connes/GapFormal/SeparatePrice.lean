import Connes.GapFormal.CompatibleCut

/-! Dinur/paper/costdirect.tex eq:separate. The entropy charge
interpolates between the two-vector and single-event costs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Support
variable {J : Type} {price : J → Penalty} {x T d i D : ℝ} (h : Support x T)
include h

omit h in
/-- The reciprocal penalty parameter gives the desired loss multiplier (eq:separate). -/
lemma inverse : 1+1/(1/(x*T-1)) = x*T := by
  rw [one_div,one_div,inv_inv]
  ring

/-- The dual penalty is strictly positive under the support condition (eq:separate). -/
lemma positive : 0 < 1/(x*T-1) := div_pos zero_lt_one (sub_pos.mpr h.pos)

omit h in
/-- Combine the separation and support prices to cover the larger image multiplier (eq:separate). -/
lemma covers (ht : Funds price 1 (1/(x*T-1)) T)
    (hs : separationPrice ∈ Set.range price)
    (hd : 0 ≤ d) (c : Cost price d i D) :
    d+max 1 (1/(x*T-1))*i ≤ 2*max (628/1000) (T/2)*D := by
  have he := hd.trans c.full
  rcases le_total 1 (1/(x*T-1)) with e|e
  · rw [max_eq_right e,← one_mul d]
    exact (ht.use c hd).trans (mul_le_mul_of_nonneg_right (by
      linarith only [le_max_right (628/1000) (T/2)]) he)
  · rw [max_eq_left e,one_mul]
    exact (c.separation hs).trans (mul_le_mul_of_nonneg_right (by
      linarith only [le_max_left (628/1000) (T/2)]) he)

end Support

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  (P : Lens A ι) (Q : Lens B κ) (bad : A → B → Bool)

/-- The left image cut commutes with the rejection projection (eq:separate). -/
lemma left_cut_comm : (P.cut ⊗ₖ (1 : Op κ))*losing P Q bad =
    losing P Q bad*(P.cut ⊗ₖ (1 : Op κ)) := by
  unfold losing select
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [BridgeWalsh.product,← mul_kronecker_mul,P.commute,Matrix.mul_one,Matrix.one_mul]
  · rw [Matrix.mul_zero,Matrix.zero_mul]

/-- The right image cut commutes with the rejection projection (eq:separate). -/
lemma right_cut_comm : ((1 : Op ι) ⊗ₖ Q.cut)*losing P Q bad =
    losing P Q bad*((1 : Op ι) ⊗ₖ Q.cut) := by
  unfold losing select
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [BridgeWalsh.product,← mul_kronecker_mul,Q.commute,Matrix.mul_one,Matrix.one_mul]
  · rw [Matrix.mul_zero,Matrix.zero_mul]

/-- Sub-event transfer from any chosen summary to the verifier's actual loss (eq:separate). -/
theorem restrict_event {good : A → B → Bool}
    (h : ∀ a b, good a b = true → bad a b = false) (v : ι × κ → ℂ) :
    N₂ (losing P Q bad *ᵥ v) ≤ event v P.toProjectors Q.toProjectors (fun a b => !good a b) := by
  rw [losing_eq,event,event]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have h₁ := h a b
  have h₂ := pair_nn v (P.pos a) (Q.pos b)
  cases he : good a b <;> simp [he] at h₁ ⊢
  · split <;> first | assumption | exact le_rfl
  · simp [h₁]

#print axioms Support.covers
#print axioms restrict_event
end MIPStar.GapFormal.ScalePrice
