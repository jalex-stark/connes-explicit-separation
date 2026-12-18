import scratch.connes.Stack.Interface
import scratch.connes.Stack.Expansion
import scratch.connes.AltPort.MatrixALTLemma4_2
import scratch.connes.AltPort.MatrixNonzeroScalarPartition
import scratch.connes.AltPort.MatrixProjectionCompletion

/-! FINITE2 §5. Prune the stacked tuple by the finite ALT lemma and
split its identity block into rank-one pieces. Normalize the total edit
by d, keeping the gap on each nonzero corner with denominator m. -/

namespace MIPStar.Connes.Stack

open AltPort Matrix Finset Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ}

set_option exponentiation.threshold 1024

private theorem edit_arith {x y a b e z : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hs : a * x = b * y)
    (hy : y ≤ 2 * e * z + 128 * e * z / (1 / 2 : ℝ)^31)
    (hz : b * z ≤ 4 * a * (1 / 2 : ℝ)^721) :
    x ≤ 2 * e * (1 / 2 : ℝ)^681 := by
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [hs]
  norm_num at hy hz ⊢
  linarith only [mul_le_mul_of_nonneg_left hy hb, mul_le_mul_of_nonneg_left hz he,
    mul_nonneg ha.le he]

theorem partition_pos [NeZero m] {v : Fin h → UnitaryMatrix m} {c : ℝ}
    (P : MatrixScalarGapPartition v c) : 0 < P.n := by
  by_contra! hp
  have ht := P.sum_one
  letI : IsEmpty (Fin P.n) := ⟨fun i => by have := i.isLt; omega⟩
  rw [sum_of_isEmpty] at ht
  exact zero_ne_one ht

/-- A doubled, edited tuple with an actual scalar-gap partition. -/
theorem prune [NeZero d] [NeZero m] [NeZero h] {U : Fin h → UnitaryMatrix d}
    (C : OverlapCover U n) (B : Column U C.Q m) :
    ∃ W : Fin (h + h) → UnitaryMatrix m,
      (∑ j, rectHSNorm d ((W j).val - (Fin.append B.v B.v j).val)^2) ≤
        2 * (h : ℝ) * (1 / 2 : ℝ)^681 ∧
      ∃ R : MatrixScalarGapPartition W ((1 / 2 : ℝ)^70),
        (∀ i, R.E i ≠ 0) ∧ 0 < R.n ∧ R.n ≤ m := by
  let P := matrixProjectionCompletion B.E
  have hP := matrixProjectionCompletion_isStarProjection B.E B.projection B.orthogonal
  have ho := matrixProjectionCompletion_orthogonal B.E B.projection B.orthogonal
  have hs := matrixProjectionCompletion_sum B.E
  have hz : P none = 0 := by simp [P, B.sum_one]
  have hr (i : Option (Fin n)) (j : Fin h) : Commute (P i) (B.v j).val := by
    cases i with
    | none => rw [hz]; exact Commute.zero_left _
    | some i => exact B.reducing i j
  have hξ (i : Fin n) : 0 ≤ error B i :=
    mul_nonneg (by norm_num) (matrixIntertwiningEnergy_nonneg _ _ _ _)
  obtain ⟨E, W, hE, horth, hsum, _, hred, hbad, _, _, _, hdist, hgap⟩ :=
    exists_matrixPartition_ALT_lemma4_2 B.v P hP ho hs hr
      (show (0 : ℝ) < (1 / 2 : ℝ)^31 by norm_num) (error B) hξ
      (fun i p hp hle hrank => expand B C.proj C.expansion i p hp hle hrank)
  refine ⟨W, ?_, ?_⟩
  · have hn : matrixTraceReal m (P none) = 0 := by simp [hz, matrixTraceReal]
    rw [hn, mul_zero, add_zero] at hdist
    apply edit_arith (Nat.cast_pos.mpr (NeZero.pos d)) (Nat.cast_nonneg m)
      (Nat.cast_nonneg h) _ hdist (error_sum B C.sum_energy)
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => scale_norm d m _
  · rw [show ((1 / 2 : ℝ)^31)^2 / 256 = (1 / 2 : ℝ)^70 by norm_num] at hgap
    obtain ⟨R, _⟩ := exists_matrixScalarGapPartition_refinement W _
      E hE horth hsum hred hbad hgap
    obtain ⟨S, hne, hle, _⟩ := MatrixScalarGapPartition.exists_nonzero W R
    exact ⟨S, hne, partition_pos S, hle⟩

#print axioms partition_pos
#print axioms prune

end MIPStar.Connes.Stack
