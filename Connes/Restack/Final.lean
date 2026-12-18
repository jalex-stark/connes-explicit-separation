module

public import Connes.Restack.Transfer

@[expose] public section
/-! FINITE2 §§4–5 with the revised overlap-cover parameters. The
output retains the original trace denominator for the partial isometry
and uses the intrinsic denominator of the stacked tuple for smoothing. -/

namespace MIPStar.Connes.Restack

open ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

/-- The two-sign estimate only spends 59 places in the UCP tolerance.
Allow one more place for the cutoff and edit, then one for normalization. -/
theorem stack_sharp (C : Refine.OverlapCover U n) {b : ℝ} (g : Crown.Ready U b)
    (hb : b ≤ (1/2:ℝ)^222) :
    ∃ m, NeZero m ∧ ∃ (W : Fin (h+h) → UnitaryMatrix m)
      (Y : Matrix (Fin m) (Fin d) ℂ) (P : MatrixScalarGapPartition W ((1/2:ℝ)^70)),
      (∀ i, P.E i ≠ 0) ∧ m ≤ 3*d ∧ Refine.NormalSmooth W ∧
      IsStarProjection (Yᴴ*Y) ∧ matrixTraceReal d (1-Yᴴ*Y) ≤ (1/2:ℝ)^54 ∧
      matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2:ℝ)^124 := by
  obtain ⟨m, hm, ⟨R⟩⟩ := exists_pruned C
  obtain ⟨F, hF, _, hc⟩ := g
  have hs := normalize_pruned R (transfer_ucp R F hF hb hc)
  exact ⟨m, hm, R.W, R.Y, R.partition, R.partition_nonzero, R.dim_le, hs,
    R.partial_isometry, R.coverage.trans (by norm_num), R.intertwining.trans (by norm_num)⟩

/-- Reconstruction from the common ready tolerance used for the cover. -/
theorem stack (C : Refine.OverlapCover U n) {b : ℝ} (g : Crown.Ready U b)
    (hb : b ≤ (1/2:ℝ)^240) :
    ∃ m, NeZero m ∧ ∃ (W : Fin (h+h) → UnitaryMatrix m)
      (Y : Matrix (Fin m) (Fin d) ℂ) (P : MatrixScalarGapPartition W ((1/2:ℝ)^70)),
      (∀ i, P.E i ≠ 0) ∧ m ≤ 3*d ∧ Refine.NormalSmooth W ∧
      IsStarProjection (Yᴴ*Y) ∧ matrixTraceReal d (1-Yᴴ*Y) ≤ (1/2:ℝ)^54 ∧
      matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2:ℝ)^124 :=
  stack_sharp C g (hb.trans (by norm_num))

#print axioms stack_sharp
#print axioms stack

end MIPStar.Connes.Restack
