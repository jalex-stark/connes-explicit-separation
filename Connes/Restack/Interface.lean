module

public import Connes.Stack.Column
public import Connes.Refine.Interface
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §§4–5. Output of the stacking and pruning argument. Normalized
rectangular estimates all use d, including the edit on the m-dimensional space. -/

namespace MIPStar.Connes.Restack

open ThomGame.Analysis Matrix Refine
open Stack (Column)
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}

/-- One stacked family, its repaired doubled tuple, and a large partial
isometry intertwining that tuple with two copies of the original one. -/
structure Pruned (C : OverlapCover U n) (m : ℕ) extends Column U C.Q m where
  dim_le : m ≤ 3 * d
  dim_nonzero : NeZero m
  energy : (∑ i, matrixIntertwiningEnergy d v U (J i)) ≤ (1 / 2 : ℝ)^373
  energy_inv : (∑ i, matrixIntertwiningEnergy d (fun j => (v j)⁻¹)
    (fun j => (U j)⁻¹) (J i)) ≤ (1 / 2 : ℝ)^373
  W : Fin (h + h) → UnitaryMatrix m
  edit : (∑ j, rectHSNorm d ((W j).val - (Fin.append v v j).val)^2) ≤
    2 * (h : ℝ) * (1 / 2 : ℝ)^332
  partition : MatrixScalarGapPartition W ((1 / 2 : ℝ)^70)
  partition_nonzero : ∀ i, partition.E i ≠ 0
  partition_pos : 0 < partition.n
  partition_le : partition.n ≤ m
  Y : Matrix (Fin m) (Fin d) ℂ
  partial_isometry : IsStarProjection (Yᴴ * Y)
  coverage : matrixTraceReal d (1 - Yᴴ * Y) ≤ 21 * (1 / 2 : ℝ)^59
  cutoff_energy : matrixIntertwiningEnergy d U v Y ≤ (1 / 2 : ℝ)^183
  intertwining : matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1 / 2 : ℝ)^180
  intertwining_inv : matrixIntertwiningEnergy d (fun j => (Fin.append U U j)⁻¹)
    (fun j => (W j)⁻¹) Y ≤ (1 / 2 : ℝ)^180

end MIPStar.Connes.Restack
