module

public import Connes.ATCutMass.Balance

@[expose] public section
/-!
# The first correction is small on its own support

Use the fact that the selected projection has small energy in
addition to being a cut of the smoothed input. Subsequent steps use
the original correction estimates.
-/
namespace MIPStar.Connes.ATCutMass

open ThomGame.Analysis
open Refine (Channel)
open ATCutCredit (move cap lo hi noise)
open BroadClip (PairBound)
open Pulse (Profile variance)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {β s m t : ℝ}
  {c : Channel U β} {X W P Y : CMatrix d}

omit [NeZero h] in
theorem comparison (c : Channel U β) (hp : IsStarProjection P) (hs : s ∈ Set.Icc (1/2:ℝ) (9/16)) :
    let W := matrixSpectralCut (c.F P) s
    hsNorm (W-P)^2 ≤ 16/7*variance (c.F P) + 2*(hsNorm (W-c.T W) * hsNorm (W-P)) := by
  intro W
  have hy := c.pos P hp.nonneg
  have hw : IsStarProjection W := matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian _
  have ht := normalizedTrace_re_mono (mismatch hy (Pulse.map_le c hp.le_one) hs)
  rw [normalizedTrace_sub,normalizedTrace_add,Complex.sub_re,Complex.add_re,
    normalizedTrace_real_smul,normalizedTrace_real_smul,c.trace] at ht
  rw [hsNorm_sub_sq_selfAdjoint hw.isSelfAdjoint hp.isSelfAdjoint,hw.isIdempotentElem.eq,
    hp.isIdempotentElem.eq,variance]
  unfold W
  linarith only [ht,compare (P:=P) c hw]

omit [NeZero d] [NeZero h] in
theorem scalarBound {u x v z b : ℝ} (hm : 0 ≤ m) (ht : t ≤ (1/2)^70*m)
    (hl : x^2 ≤ 16/7*v + 2*(b*x))
    (hv : v ≤ 5/4*u + 10*2^33*z)
    (hz : z ≤ noise t) (hx : u ≤ move (cap 0*m) t)
    (hb : b^2 ≤ 2^27*(16*(cap 1*m))) : x^2 ≤ (11/64)^2*m := by
  norm_num [noise,move,cap] at hz hx hb
  linarith only [hm,ht,hl,hv,hz,hx,hb,sq_nonneg (16*b-x)]

theorem movement (a : Profile c) (k : PairBound c (2^26)) (hp : IsStarProjection P)
    (hm : 0 ≤ m) (ht : t ≤ (1/2)^70*m)
    (hz : matrixCoordinateEnergy U (c.F P) ≤ noise t)
    (hx : hsNorm (c.F P-P)^2 ≤ move (cap 0*m) t)
    (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (he : matrixCoordinateEnergy (Layered.dilute U) (matrixSpectralCut (c.F P) s) ≤ cap 1*m) :
    hsNorm (matrixSpectralCut (c.F P) s-P) ≤ 11/64 * Real.sqrt m := by
  rw [Layered.energy] at he
  have hw := matrixSpectralCut_isStarProjection (c.pos _ hp.nonneg).isSelfAdjoint.isHermitian s
  have hb := (back k hw.nonneg).trans
    (mul_le_mul_of_nonneg_left (show matrixCoordinateEnergy U (matrixSpectralCut (c.F P) s) ≤
      16*(cap 1*m) from by linarith only [he]) (by norm_num))
  have h := scalarBound hm ht (comparison c hp (s:=s) hs) (Pulse.profile a hp) hz hx hb
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt hm]; exact h) (by positivity)

end
end MIPStar.Connes.ATCutMass
