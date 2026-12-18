module

public import Connes.Stack.Transport
public import Connes.Stack.Scale

@[expose] public section
/-! FINITE2 §5, equation (14) with normalization by the column dimension m.
The hypotheses are exactly the projection and expansion fields of the cover.
The error is later multiplied by m/d when returning to original normalization. -/

namespace MIPStar.Connes.Stack

open ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ}

private theorem scale_gap [NeZero m] [NeZero d] (v : Fin h → UnitaryMatrix m)
    (U : Fin h → UnitaryMatrix d) (J : Matrix (Fin d) (Fin m) ℂ) (p : CMatrix m)
    (t : (1 / 2 : ℝ)^31 * matrixTraceReal d p - 4 * matrixIntertwiningEnergy d v U J ≤
      matrixIntertwiningEnergy d v v p) :
    (1 / 2 : ℝ)^31 * matrixTraceReal m p - 4 * matrixIntertwiningEnergy m v U J ≤
      matrixCoordinateEnergy v p := by
  rw [← matrixIntertwiningEnergy_eq_coordinate]
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos m) : (0 : ℝ) < m)).mp
  rw [mul_sub, mul_left_comm (m : ℝ) ((1/2 : ℝ)^31), mul_left_comm (m : ℝ) 4,
    scale_trace m d, scale_energy m d, scale_energy m d]
  have ht := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) d)
  rwa [mul_sub, mul_left_comm (d : ℝ) ((1/2 : ℝ)^31), mul_left_comm (d : ℝ) 4] at ht

theorem expand [NeZero m] [NeZero d] {U : Fin h → UnitaryMatrix d}
    {Q : Fin n → CMatrix d} (B : Column U Q m) (hQ : ∀ i, IsStarProjection (Q i))
    (hexp : ∀ i (p : CMatrix d), IsStarProjection p → p ≤ Q i →
      2 * p.rank ≤ (Q i).rank →
      (1 / 2 : ℝ)^30 * (normalizedTrace p).re ≤ matrixCoordinateEnergy U p)
    (i : Fin n) (p : CMatrix m) (hp : IsStarProjection p)
    (hle : p ≤ B.E i) (hr : 2 * p.rank ≤ (B.E i).rank) :
    (1 / 2 : ℝ)^31 * matrixTraceReal m p - error B i ≤ matrixCoordinateEnergy B.v p := by
  have hj : IsStarProjection ((B.J i)ᴴ * B.J i) := by rw [B.initial]; exact B.projection i
  obtain ⟨hy, hle', hr'⟩ := move_projection (B.initial i) (B.projection i) hp hle
  rw [B.final] at hle'
  have hsize := support_ranks (B.initial i) (B.final i) (B.projection i) (hQ i)
  have hc := hexp i _ hy hle' (by rwa [hr', ← hsize])
  have htr : matrixTraceReal d (B.J i * p * (B.J i)ᴴ) = matrixTraceReal d p := by
    rw [matrixTraceReal_projection_rank d hy, matrixTraceReal_projection_rank d hp, hr']
  have tc : (normalizedTrace (B.J i * p * (B.J i)ᴴ)).re = matrixTraceReal d p :=
    (normalizedTrace_re _).trans htr
  rw [tc, ← matrixIntertwiningEnergy_eq_coordinate] at hc
  apply scale_gap B.v U (B.J i) p
  have ht := energy_transfer d U B.v hj hp
  linarith only [hc, ht]

#print axioms expand

end MIPStar.Connes.Stack
