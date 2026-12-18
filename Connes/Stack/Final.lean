module

public import Connes.Stack.Build
public import Connes.Stack.Cutoff
public import Connes.Stack.Prune
public import Connes.Stack.Edit

@[expose] public section
/-! FINITE2 §§4–5. From an overlap cover to the cut, pruned, doubled
tuple, its scalar-gap partition and the original inclusion maps. -/

namespace MIPStar.Connes.Stack

open ThomGame.Analysis Matrix Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m n h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

set_option exponentiation.threshold 1024

/-- Coverage forces a quantitative lower bound on the stacked dimension. -/
theorem dimension_lower {Y : Matrix (Fin m) (Fin d) ℂ} (hY : IsStarProjection (Yᴴ * Y))
    {s : ℝ} (hc : matrixTraceReal d (1 - Yᴴ * Y) ≤ s) :
    (1 - s) * (d : ℝ) ≤ m := by
  have hone : matrixTraceReal d (1 : CMatrix d) = 1 := by
    rw [matrixTraceReal, ← normalizedTrace_re, normalizedTrace_one, Complex.one_re]
  rw [matrixTraceReal_sub, hone, matrixTraceReal_projection_rank d hY] at hc
  have h₁ : 1 - s ≤ ((Yᴴ * Y).rank : ℝ) / d := by linarith only [hc]
  have h₂ : (Yᴴ * Y).rank ≤ m := by
    simpa only [Fintype.card_fin] using
      (Matrix.rank_mul_le_left Yᴴ Y).trans Yᴴ.rank_le_card_width
  exact ((le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos d))).mp h₁).trans
    (Nat.cast_le.mpr h₂)

/-- For any choice of column, the edit and intertwining bounds hold with
room in their exponents. -/
theorem prune_column (C : OverlapCover U n) (B : Column U C.Q m) :
    ∃ R : Pruned C m, R.toColumn = B ∧
      (∑ j, rectHSNorm d ((R.W j).val - (Fin.append R.v R.v j).val)^2) ≤
        2 * (h : ℝ) * (1 / 2 : ℝ)^681 ∧
      matrixIntertwiningEnergy d (Fin.append U U) R.W R.Y ≤ (1 / 2 : ℝ)^355 := by
  have hdim : m ≤ 3 * d := B.size.trans_le C.sum_rank
  have hc : (normalizedTrace (1 - B.Tᴴ * B.T : CMatrix d)⁺).re ≤
      9 * (1 / 2 : ℝ)^140 := by rw [B.gram]; exact C.coverage
  obtain ⟨Y, hY, hcov, hcut⟩ := cutoff U B.v B.T hdim (B.column_energy.trans C.sum_energy) hc
  have hm : (0 : ℝ) < m := lt_of_lt_of_le
    (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos d))) (dimension_lower hY hcov)
  letI : NeZero m := ⟨(Nat.cast_pos.mp hm).ne'⟩
  obtain ⟨W, hedit, P, hne, hpos, hle⟩ := prune C B
  have hd : (∑ j, rectHSNorm d ((W j).val - (Fin.append B.v B.v j).val)^2) ≤
      2 * (h : ℝ) * (1 / 2 : ℝ)^658 :=
    hedit.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  have hint := double_edit_energy U B.v W hY hcut hd
  have hint' : matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1 / 2 : ℝ)^344 :=
    hint.trans (by norm_num)
  have hen := B.pieces_energy.trans C.sum_energy
  exact ⟨{
    toColumn := B, dim_le := hdim, dim_nonzero := inferInstance, energy := hen
    energy_inv := by simpa only [energy_inv] using hen
    W := W, edit := hd, partition := P, partition_nonzero := hne, partition_pos := hpos
    partition_le := hle, Y := Y, partial_isometry := hY, coverage := hcov
    cutoff_energy := hcut, intertwining := hint'
    intertwining_inv := by simpa only [energy_inv] using hint'
  }, rfl, hedit, hint⟩

/-- FINITE2 §§4–5 through pruning, including the cutoff estimate (17). -/
theorem exists_pruned (C : OverlapCover U n) :
    ∃ m : ℕ, NeZero m ∧ Nonempty (Pruned C m) := by
  obtain ⟨m, ⟨B⟩⟩ := build U C.proj
  obtain ⟨R, _⟩ := prune_column C B
  exact ⟨m, R.dim_nonzero, ⟨R⟩⟩

#print axioms dimension_lower
#print axioms prune_column
#print axioms exists_pruned

end MIPStar.Connes.Stack
