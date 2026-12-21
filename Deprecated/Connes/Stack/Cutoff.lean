import Connes.Stack.Cutoff

/-! Declarations formerly in `Connes.Stack.Cutoff` that no main theorem uses. -/

/-! FINITE2 §4, directly selecting a threshold polar factor. We use the
rectangular coarea estimate on T itself over [3/8,3/4]. Thus the initial
projection is explicit and the lost mass is controlled by the positive
part of 1 - Tᴴ T, retaining the original normalization. -/

namespace MIPStar.Connes.Stack

open AltPort Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {d m h : ℕ}

/-- Uniform energy and coverage of the same partial isometry, using the
dimension bound m ≤ 3d and the exact estimates from the cover. -/
theorem cutoff [NeZero h] (U : Fin h → UnitaryMatrix d)
    (v : Fin h → UnitaryMatrix m) (T : Matrix (Fin m) (Fin d) ℂ)
    (hdim : m ≤ 3 * d)
    (he : matrixIntertwiningEnergy d U v T ≤ (1 / 2 : ℝ)^721)
    (hc : (normalizedTrace (1 - Tᴴ * T : CMatrix d)⁺).re ≤ 9 * (1 / 2 : ℝ)^140) :
    ∃ Y : Matrix (Fin m) (Fin d) ℂ, IsStarProjection (Yᴴ * Y) ∧
      matrixTraceReal d (1 - Yᴴ * Y) ≤ 21 * (1 / 2 : ℝ)^140 ∧
      matrixIntertwiningEnergy d U v Y ≤ (1 / 2 : ℝ)^357 := by
  have hsize : Fintype.card (Fin m) + Fintype.card (Fin d) ≤ 4 * d := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨b, hb, hcost⟩ := exists_matrixThresholdPolar_energy_le d hsize U v T
    (show (0 : ℝ) < 3/8 by norm_num)
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  have hb1 : b ≤ 3/4 := hb.2.trans (by norm_num)
  refine ⟨_, matrixThresholdPolar_partialIsometry T hb0, ?_, ?_⟩
  · refine (threshold_coverage T hb0 hb1).trans ?_
    linarith only [hc]
  · refine hcost.trans ?_
    have hs : Real.sqrt (matrixIntertwiningEnergy d U v T) ≤ (1 / 2 : ℝ)^360 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, he.trans (by norm_num)⟩
    linarith only [hs]

#print axioms cutoff

end MIPStar.Connes.Stack
