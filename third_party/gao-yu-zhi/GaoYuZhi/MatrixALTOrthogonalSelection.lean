/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixALTOrthogonalSelection.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import GaoYuZhi.MatrixKit.Extras
public import GaoYuZhi.MatrixALTSelectionFamily
public import GaoYuZhi.MatrixFiniteResolventRounding

/-!
# Selected trajectory partial sums and rank-doubling bound
-/

@[expose] public section
namespace MIPStar.Connes.AltPort

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h : Nat}

theorem matrixFiniteTrajectory_partialSum {n : Nat} (S : Nat → CMatrix d) (F : Fin n → CMatrix d)
    {S₀ : CMatrix d} (hzero : S 0 = S₀) (hstep : ∀ i : Fin n, S (i.val + 1) = S i + F i)
    (k : Nat) (hk : k ≤ n) : S k = matrixProjectionPartialSum S₀ (matrixExtendFiniteFamily F) k := by
  induction k with
  | zero => simpa only [matrixProjectionPartialSum_zero] using hzero
  | succ k ih =>
    have hkn : k < n := by omega
    rw [hstep ⟨k, hkn⟩, matrixProjectionPartialSum_succ, ih (by omega),
      matrixExtendFiniteFamily_apply F ⟨k, hkn⟩]

theorem matrixProjectionImprovement_rank_lt_twice [NeZero d] (U : Fin h → UnitaryMatrix d)
    {κ α : ℝ} {p F : CMatrix d} (hp : IsStarProjection p) (hne : p ≠ 0)
    (hI : MatrixProjectionImprovement U κ α p F) : F.rank < 2 * p.rank := by
  have he := hI.2.2.2.1
  simp only [normalizedTrace_re] at he
  change matrixTraceReal d F ≤ (5 / 3 : ℝ) * matrixTraceReal d p at he
  rw [matrixTraceReal_projection_rank d hI.1, matrixTraceReal_projection_rank d hp,
    ← mul_div_assoc] at he
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hr := (div_le_div_iff_of_pos_right hd).mp he
  have hp0 : (0 : ℝ) < p.rank := Nat.cast_pos.mpr (matrixProjection_rank_pos hp hne)
  have hh : (F.rank : ℝ) < 2 * (p.rank : ℝ) := by linarith only [hr, hp0]
  exact_mod_cast hh

end MIPStar.Connes.AltPort
