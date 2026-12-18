import Connes.MatrixSupport.Trace
import Connes.ProbeWindow.Candidate
import Connes.Wide.Terminal

/-! Weighted perturbation as in Quota.Cap. Keep one budget for
the hard cut and the tested energy in Wide.candidate_of_test. -/
namespace MIPStar.Connes.ProbeWindow
open MIPStar.Connes.MatrixSupport

open AltPort
open Wide (outside leak_bound outside_proj)
open Permit (Allowance)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m d h : ℕ} {U : Fin h → UnitaryMatrix d} {S y : CMatrix d} {ρ : ℝ}

private theorem young (X Y : CMatrix m) :
    hsNorm (X+Y)^2 ≤ 11/10*hsNorm X^2 + 11*hsNorm Y^2 := by
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_add_le X Y) 2,
    sq_nonneg (hsNorm X - 10 * hsNorm Y)]

private theorem above (v : Fin h → UnitaryMatrix m) (X Y : CMatrix m) :
    matrixCoordinateEnergy v (X+Y) ≤
      11/10*matrixCoordinateEnergy v X + 11*matrixCoordinateEnergy v Y := by
  have hj (j : Fin h) :
      hsNorm ((v j).val * (X + Y) - (X + Y) * (v j).val) ^ 2 ≤
      11/10 * hsNorm ((v j).val * X - X * (v j).val) ^ 2 +
      11 * hsNorm ((v j).val * Y - Y * (v j).val) ^ 2 := by
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
    exact young _ _
  have he := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j) (lazyMarkovWeight_nonneg h)
  simpa only [matrixCoordinateEnergy, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_add, mul_left_comm (lazyMarkovWeight h) (11/10),mul_left_comm (lazyMarkovWeight h) (11)] using he

theorem perturb [NeZero h] (v : Fin h → UnitaryMatrix m) (X Y : CMatrix m) :
    matrixCoordinateEnergy v Y ≤ 11/10*matrixCoordinateEnergy v X + 11*hsNorm (X-Y)^2 := by
  have he := above v X (Y-X)
  rw [add_comm,sub_add_cancel] at he
  have hh := matrixIntertwiningEnergy_le_hsNorm_sq m v v (Y-X)
  rw [matrixIntertwiningEnergy_eq_coordinate, rectHSNorm_eq_hsNorm,hsNorm_sub_comm] at hh
  linarith only [he,hh]

theorem candidate_of_test [NeZero h] (k : Allowance d ρ) (hy : IsStarProjection y)
    (hp : 0 < (normalizedTrace y).re)
    (hk₀ : 1-k.R ≤ k.B)
    (hb : (normalizedTrace (k.B*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re)
    (ho : (normalizedTrace (outside S * y)).re ≤ 1/16 * (normalizedTrace y).re)
    (he : matrixCoordinateEnergy U y / 28 + (normalizedTrace (k.B*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re) :
    ∃ q, Candidate U k S q ∧ q.rank ≤ y.rank := by
  have hmark := normalizedTrace_mul_re_mono hy.nonneg hk₀
  rw [normalizedTrace_mul_comm y,normalizedTrace_mul_comm y] at hmark
  obtain ⟨hb,hk⟩ := k.compress y hy hb
  let R := k.R
  have hr : IsStarProjection R := k.proj
  let q := matrixHalfProjection (R * y * R)
  have hq : IsStarProjection q := matrixHalfProjection_isStarProjection _
  have hd : hsNorm (q-y)^2 ≤ 2*(normalizedTrace ((1-R)*y)).re := by
    rw [hsNorm_sub_comm,normalizedTrace_re]
    exact matrixHalfProjection_compression_distance_le d hr hy
  have ht : (normalizedTrace y).re - 2*(normalizedTrace ((1-R)*y)).re ≤ (normalizedTrace q).re := by
    simp only [normalizedTrace_re]
    exact matrixHalfProjection_compression_trace_ge d hr hy
  refine ⟨q,⟨hq,?_,matrixHalfProjection_compression_le hr hy,?_,?_,hk⟩,
    matrixHalfProjection_compression_rank_le hr hy⟩
  · intro hz
    rw [hz] at ht
    have h₀ : (normalizedTrace (0 : CMatrix d)).re = 0 := by simp [normalizedTrace]
    linarith only [hp,ht,hb,h₀]
  · have hc := perturb U y q
    rw [hsNorm_sub_comm] at hc
    linarith only [hc,he,hd,ht,hb,hp,hmark,sq_nonneg (hsNorm (q-y))]
  · have hh := leak_bound (outside S) (outside_proj S) hy hq
    linarith only [hh,ho,hd,ht,hb,hp]

end MIPStar.Connes.ProbeWindow
