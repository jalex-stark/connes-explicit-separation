import Connes.GapFormal.RimScalar

/-! costpacked.tex. Bias of the second mask using field rather than binary zeros. -/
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

variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

namespace Vectors
omit [Fintype V] in
/-- The second mask has absolute bias at most 0.43 at every nonzero frequency (sec:packed). -/
theorem frequency (q : Fintype.card F = 2^18) {x : V} (hx : x ≠ 0) :
    |(U Index).E (fun j => (U Fˣ).E
      (fun a => phase (P.form x (a.val • W.w j))))| ≤ 43/100 := by
  have h : P.form x ≠ 0 := fun e => hx (P.form.injective (e.trans (map_zero _).symm))
  have k (j : Index) :
      -(1/262143) ≤ (U Fˣ).E (fun a => phase (P.form x (a.val • W.w j))) ∧
      (U Fˣ).E (fun a => phase (P.form x (a.val • W.w j))) ≤
        flag (P.form x (W.w j) = 0) := by
    simp only [map_smul,smul_eq_mul]
    by_cases e : P.form x (W.w j) = 0
    · simp only [e,mul_zero,phase_zero,Draw.const,yes trivial]; norm_num
    · rw [units_mean q e,no e]; norm_num
  rw [abs_le]
  constructor
  · refine (by norm_num : -(43/100:ℝ) ≤ -(1/262143)).trans ?_
    conv_lhs => rw [← (U Index).const (-(1/262143))]
    exact Draw.mono _ fun i => (k i).1
  · refine (Draw.mono _ fun i => (k i).2).trans ?_
    simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
    rw [sum_flag _ (fun j => P.form x (W.w j) = 0)]
    have y : ((zeros (P.form x) W.w).card:ℝ) ≤ 204781911 := by exact_mod_cast W.small _ h
    change (476237004:ℝ)⁻¹ * (zeros (P.form x) W.w).card ≤ _
    linarith only [y]

end Vectors
#print axioms Vectors.frequency
end MIPStar.GapFormal.ScalePrice.Incidence
