import Connes.GapFormal.ScaleSlope
import Connes.GapFormal.ScalePiece0
import Connes.GapFormal.ScalePiece1
import Connes.GapFormal.ScalePiece2
import Connes.GapFormal.ScalePiece3

/-! Dinur/paper/costscaleprice.tex eq:scalederivative. The quadratic
is subtracted inside the antiderivative. Its remainder is monotone. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Penalty
open Channel.Fee Bill
set_option maxHeartbeats 1400000

/-- Exact degree thirteen subsolution on the entire spectral unit interval (eq:scalederivative). -/
theorem scale_certificate : Certificate prim slopeP := by
  refine ⟨prim_pair,slope_nn,?_⟩
  intro x hx hy
  rw [← sub_nonneg,retained]
  split
  next e =>
    apply lower0 x hx
    norm_num [affine,sideFee,z,lam,β] at e
    linarith
  next e =>
    push Not at e
    split
    next a =>
      apply lower1 x <;> norm_num [affine,sideFee,z,lam,β] at e a <;> linarith
    next a =>
      push Not at a
      split
      next b =>
        apply lower2 x <;> norm_num [affine,keep,β] at a b <;> linarith
      next b =>
        apply lower3 x _ hy
        norm_num [affine,keep,β] at b
        linarith

#print axioms scale_certificate
end MIPStar.GapFormal.ScalePrice.Grove.Penalty
