module

public import Connes.ProbeWindow.Excess
public import Connes.JointTest.Leak

@[expose] public section
/-! A geometric lower bound for the distance from a low-rank test
to a transported positive image, up to its smoothed energy. -/
namespace MIPStar.Connes.ProbeWindow

open ThomGame.Analysis Gauge
open JointTest (leak)
open FaceTest (separation)
open CommonCut (First Route Schedule excess_apply)
open Wide (outside outside_proj)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {sch : Schedule γ β ν η ρ}
variable {p X Y Z : CMatrix d}

theorem balance {e x : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x) :
    (2^26/7) * Real.sqrt (e * x) ≤ 3/2 * 2^49 * e + x/24 := by
  rw [Real.sqrt_mul he]
  have hh := sq_nonneg (12 * (2^26/7) * Real.sqrt e - Real.sqrt x)
  rw [sub_sq,mul_pow,Real.sq_sqrt he,Real.sq_sqrt hx] at hh
  linarith only [hh,he]

theorem distance [NeZero d] [NeZero h] {a : Route sch (Layered.dilute U) n}
    {c : Channel (Layered.dilute U) β} (j : Joint a) (b : First a c) (i : Fin n)
    (hp : IsStarProjection p)
    (hm : (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (b.Q i)).re)
    (hx : IsSelfAdjoint X) (hs : p*X = X)
    (hy : 0 ≤ Y) (hle : Y ≤ b.Q i) (hn : hsNorm Y ≤ hsNorm X) :
    3/10 * hsNorm X^2 ≤ hsNorm (X-c.symm Y)^2 +
      2^49 * matrixCoordinateEnergy U (c.symm Y) := by
  have hz := (c.symm_pos hy).isSelfAdjoint
  have hu := pow_le_pow_left₀ (hsNorm_nonneg _) ((symmetric c).hs hy.isSelfAdjoint) 2
  have hk := (symmetric c).kadison hy.isSelfAdjoint
  have hq := (FineCut.contract_square hy (hle.trans (b.projQ i).le_one)).trans hle
  have h₀ : 0 ≤ Y*Y := by simpa only [hy.isSelfAdjoint.star_eq] using star_mul_self_nonneg Y
  have hb := normalizedTrace_mul_re_mono a.base hk
  have ho := normalizedTrace_mul_re_mono (outside_proj (Cover.state 0 a.F i)).nonneg hk
  have hl := leak b i h₀ hq
  rw [square hy.isSelfAdjoint] at hl
  have hi := (overlap j b i hp hm hz).trans
    (balance (matrixCoordinateEnergy_nonneg _ _) (sq_nonneg _))
  rw [excess_apply] at hi
  linarith only [hi,hu,hb,ho,hl,separation hp hx hz hs,pow_le_pow_left₀ (hsNorm_nonneg _) hn 2,
    sq_nonneg (hsNorm X),matrixCoordinateEnergy_nonneg U (c.symm Y)]

end MIPStar.Connes.ProbeWindow
