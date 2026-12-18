module

public import Connes.FaceTest.Integral
public import Connes.Aperture.Probe
public import Connes.SixRepair.Rate
public import Connes.Layered.Exclusion
public import Connes.Layered.Dilute
public import Connes.Pulse.Family
public import Connes.Pulse.Rounding
public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface
public import Connes.Survey.Marker
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.Refine.Mass
public import Connes.Permit.Allowance
public import Connes.Aperture.Compare
public import Connes.Refine.Numbers
public import Connes.RootCover.Energy

@[expose] public section
/-! A geometric lower bound for the distance from a low-rank test
to a transported positive image, up to its smoothed energy. -/
namespace MIPStar.Connes.FaceTest

open ThomGame.Analysis Gauge

open Survey (outside outside_proj)

open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}

variable {p X Y Z : CMatrix d}

theorem separation [NeZero d] (hp : IsStarProjection p) (hx : IsSelfAdjoint X) (hz : IsSelfAdjoint Z)
    (hs : p*X = X) :
    3/5*hsNorm X^2 ≤ 3/2*hsNorm (X-Z)^2 +
      (5/2*(normalizedTrace (p*(Z*Z))).re - 3/2*(normalizedTrace (Z*Z)).re) := by
  have ht := congrArg Complex.re (normalizedTrace_gram (p*Z))
  rw [StarMul.star_mul,hp.isSelfAdjoint.star_eq,hz.star_eq,
    ←mul_assoc,mul_assoc Z p p,hp.isIdempotentElem.eq,normalizedTrace_mul_comm (Z*p) Z,
    ←mul_assoc Z Z p,normalizedTrace_mul_comm (Z*Z),Complex.ofReal_re] at ht
  have hh := sq_nonneg (hsNorm (p*Z - (3/5:ℝ) • X))
  rw [hsNorm_sub_sq,hsNorm_real_smul,mul_pow,sq_abs,StarMul.star_mul,hp.isSelfAdjoint.star_eq,
    hz.star_eq,mul_smul_comm,normalizedTrace_real_smul,mul_assoc,hs,
    normalizedTrace_mul_comm Z X] at hh
  rw [hsNorm_sub_sq,hx.star_eq,square hz]
  linarith only [ht,hh]

theorem balance {e x : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x) :
    2^28 * Real.sqrt (e * x) ≤ 2^60 * e + x/64 := by
  rw [Real.sqrt_mul he]
  have hh := sq_nonneg (2^30 * Real.sqrt e - Real.sqrt x / 8)
  rw [sub_sq,mul_pow,div_pow,Real.sq_sqrt he,Real.sq_sqrt hx] at hh
  linarith only [hh]

end MIPStar.Connes.FaceTest
