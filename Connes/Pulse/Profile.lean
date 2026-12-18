module

public import Connes.Pulse.Active
public import Connes.Gauge.Kadison
public import Connes.Refine.Variance
public import Connes.FineCut.Trial

/-!
# A variance bound at one application of the smoother

Apply the quadratic pairing only at Y = F(P), whose energy is already
small. Trace duality and Kadison control Y − T(Y) in Hilbert–Schmidt
norm. Complete the square against P − Y to retain nearly the full
coefficient in the displacement estimate.
-/

@[expose] public section
namespace MIPStar.Connes.Pulse

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}

structure Profile (c : Channel U β) : Prop where
  sharp : FiniteUCPDefectControl U c.F ((1/2)^16) β
  pair : ∀ X : CMatrix d, (normalizedTrace (star X * (X - c.F X))).re ≤
    2^33 * matrixCoordinateEnergy U X

variable {c : Channel U β} {Y P : CMatrix d}

theorem map_le (c : Channel U β) {X : CMatrix d} (hu : X ≤ 1) : c.F X ≤ 1 := by
  have he := c.pos _ (sub_nonneg.mpr hu)
  rwa [map_sub,c.unital,sub_nonneg] at he

theorem variance_nonneg (hp : 0 ≤ Y) (hu : Y ≤ 1) : 0 ≤ variance Y :=
  (Complex.nonneg_iff.mp (normalizedTrace_nonneg _
    (sub_nonneg.mpr (FineCut.contract_square hp hu)))).1

theorem back (a : Profile c) (hy : 0 ≤ Y) :
    hsNorm (Y-c.T Y)^2 ≤ 2^34*matrixCoordinateEnergy U Y := by
  have ht := normalizedTrace_re_mono
    ((Gauge.Preserves.mk c.unital' c.pos' c.trace').kadison hy.isSelfAdjoint)
  rw [c.trace'] at ht
  have hh := a.pair Y
  rw [hy.isSelfAdjoint.star_eq,mul_sub,normalizedTrace_sub,Complex.sub_re,c.pairing,
    normalizedTrace_mul_comm (c.T Y)] at hh
  rw [hsNorm_sub_sq_selfAdjoint hy.isSelfAdjoint (c.pos' _ hy).isSelfAdjoint]
  linarith only [ht,hh]

theorem cross [NeZero d] (a : Profile c) (hp : IsStarProjection P)
    (hy : Y = c.F P) :
    (normalizedTrace (Y*(P-Y))).re ≤
      1/8*hsNorm (P-Y)^2 + 5*2^33*matrixCoordinateEnergy U Y := by
  have ho : 0 ≤ Y := hy.symm ▸ c.pos _ hp.nonneg
  have ht := (le_abs_self _).trans (abs_normalizedTrace_pairing_re_le (Y-c.T Y) (P-Y))
  rw [(ho.isSelfAdjoint.sub (c.pos' _ ho).isSelfAdjoint).star_eq,sub_mul,normalizedTrace_sub,
    Complex.sub_re] at ht
  have hh := a.pair Y
  have he : (normalizedTrace (c.T Y * (P-Y))).re ≤ 2^33*matrixCoordinateEnergy U Y := by
    rw [← c.pairing,map_sub,←hy]
    rw [ho.isSelfAdjoint.star_eq] at hh
    exact hh
  linarith only [ht,he,back a ho,sq_nonneg (4*hsNorm (Y-c.T Y)-hsNorm (P-Y))]

theorem profile [NeZero d] (a : Profile c) (hp : IsStarProjection P) :
    variance (c.F P) ≤ 5/4 * hsNorm (c.F P-P)^2 +
      10*2^33 * matrixCoordinateEnergy U (c.F P) := by
  have hh := cross a hp (Y := c.F P) rfl
  rw [mul_sub,normalizedTrace_sub,Complex.sub_re,normalizedTrace_mul_comm (c.F P) P] at hh
  rw [variance,normalizedTrace_sub,Complex.sub_re,c.trace,hsNorm_sub_comm,
    hsNorm_sub_sq_selfAdjoint hp.isSelfAdjoint (c.pos _ hp.nonneg).isSelfAdjoint,
    hp.isIdempotentElem.eq]
  rw [hsNorm_sub_sq_selfAdjoint hp.isSelfAdjoint (c.pos _ hp.nonneg).isSelfAdjoint,
    hp.isIdempotentElem.eq] at hh
  linarith only [hh]

end MIPStar.Connes.Pulse
