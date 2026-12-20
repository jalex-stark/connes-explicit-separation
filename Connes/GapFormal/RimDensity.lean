import Connes.GapFormal.RimDesign

/-! costpacked.tex. Density of the visible third row and its conditional price. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]

namespace Design
variable (D : Design F V) (P : Pairing F V)

/-- Loss factor for an erroneous character (sec:packed). -/
def price : ℝ := 262144/(2*262143)

/-- Density bound relative to the uniform label (sec:packed). -/
def factor : ℝ := (296*87765811)/(476237004*54)

/-- Compare the visible label average with the uniform label average via occupancy (sec:packed). -/
lemma density (f : Label → ℝ) (h : ∀ t, 0 ≤ f t) (C : Chart) :
    (U Index).E (fun j => (U Diag).E fun i => f (C.slot j i)) ≤
      factor * (U Label).E f := by
  have s : ∑ j, ∑ i, f (C.slot j i) ≤ 87765811 * ∑ t, f t := by
    simp_rw [C.visit _ f]
    have g (j : Index) : ∑ t ∈ C.slots j, f t =
        ∑ t, if t ∈ C.slots j then f t else 0 := by rw [← sum_filter]; simp
    simp_rw [g]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (show ((active C.slots t).card:ℝ) ≤ 87765811 by exact_mod_cast C.bound t) (h _)
  simp only [Draw.E,Draw.uniform,← mul_sum,Fintype.card_fin,Nat.cast_ofNat,factor]
  linarith only [s]

include P in
/-- Bound the conditional disagreement cost under the sampled row law (sec:packed). -/
lemma dispute (j : Index) (i : Diag) (f : V → Bool) (hf : Parity f) :
    (U Fˣ).E (fun a => (U V).E fun v => flag (f (D.point j i a.val v))) ≤ price := by
  obtain ⟨x,rfl⟩ := P.twist.complete P.symmetric P.injective hf
  rw [Draw.flip]
  conv_rhs => rw [← (U V).const price]
  refine Draw.mono _ fun v => ?_
  have k (a : Fˣ) := D.rows.scale j i a.val v
  simp only [point,k,Pairing.twist,map_smul,smul_eq_mul,bit,
    decide_eq_true_eq]
  exact unit_price D.q _

end Design
#print axioms Design.density
#print axioms Design.dispute
end MIPStar.GapFormal.ScalePrice.Incidence
