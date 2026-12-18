import Connes.MatrixSupport.Frames
import Connes.ShortPole.Polar

/-!
# Products of short polar links

Use the square-root product bound for channel energy and measure the
scalar part of a diagonal corner by the exact trace. In particular
the short mixing estimate suffices to distinguish high directions.
-/
namespace MIPStar.Connes.ShortPole
open MIPStar.Connes.MatrixSupport

open AltPort Bands
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

variable (t : Frame m I)

theorem product (X Y : CMatrix m) (hx : matrixOpNorm X ≤ 1) (hy : matrixOpNorm Y ≤ 1) :
    matrixChannelEnergy t.F.toLinearMap (X*Y) ≤
      2 * (matrixChannelEnergy t.F.toLinearMap X + matrixChannelEnergy t.F.toLinearMap Y) := by
  have h := matrixUCP_energy_sqrt_mul_le t.F t.one t.trace X Y hx hy
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (matrixUCP_energy_nonneg t.F t.one t.trace _)] at hs
  have ha := Real.sq_sqrt (matrixUCP_energy_nonneg t.F t.one t.trace X)
  have hb := Real.sq_sqrt (matrixUCP_energy_nonneg t.F t.one t.trace Y)
  nlinarith only [hs,ha,hb,sq_nonneg (Real.sqrt (matrixChannelEnergy t.F.toLinearMap X)
    - Real.sqrt (matrixChannelEnergy t.F.toLinearMap Y))]

theorem diagonal (j : I) (A : CMatrix m) (hl : t.E j * A = A) (hr : A * t.E j = A) :
    63/64 * hsNorm A^2 ≤ matrixChannelEnergy t.F.toLinearMap A +
      ‖normalizedTrace A‖^2 / mass (t.E j) := by
  let c := normalizedTrace A / normalizedTrace (t.E j)
  let Z := c • t.E j
  have ht : normalizedTrace Z = normalizedTrace A := by
    rw [show Z = c • t.E j from rfl,normalizedTrace_smul]
    exact div_mul_cancel₀ _ (normalizedTrace_projection_ne_zero (t.projection j) (t.nonzero j))
  have hp := (t.projection j).isIdempotentElem.eq
  have hs := (t.projection j).isSelfAdjoint.star_eq
  have hz : t.E j * Z = Z := by unfold Z; rw [mul_smul_comm,hp]
  have he : (normalizedTrace (star A * Z)).re = hsNorm Z^2 := by
    have h : normalizedTrace (star A * Z) = normalizedTrace (star Z * Z) := by
      have ha : star A * t.E j = star A := by simpa only [star_mul,hs] using congrArg star hl
      have hb : star Z * t.E j = star Z := by simpa only [star_mul,hs] using congrArg star hz
      have h₁ : normalizedTrace (star A * Z) = c * normalizedTrace (star A) := by
        change normalizedTrace (star A * (c • t.E j)) = _
        rw [mul_smul_comm,ha,normalizedTrace_smul]
      have h₂ : normalizedTrace (star Z * Z) = c * normalizedTrace (star Z) := by
        change normalizedTrace (star Z * (c • t.E j)) = _
        rw [mul_smul_comm,hb,normalizedTrace_smul]
      rw [h₁,h₂,normalizedTrace_star,normalizedTrace_star,ht]
    rw [h,normalizedTrace_gram,Complex.ofReal_re]
  have hb := (le_abs_self _).trans ((abs_normalizedTrace_pairing_re_le A (t.F A-Z)).trans
    (mul_le_mul_of_nonneg_left (t.mix j A hl hr) (hsNorm_nonneg _)))
  rw [mul_sub,normalizedTrace_sub,Complex.sub_re,he] at hb
  rw [show ‖normalizedTrace A‖^2 / mass (t.E j) = hsNorm Z^2 from
    (matrixCorner_scalar_norm_sq (t.projection j) (t.nonzero j) A).symm]
  change 63/64 * hsNorm A^2 ≤ hsNorm A^2 - (normalizedTrace (star A * t.F A)).re + _
  linarith only [hb]

variable {t} {i j : I} {X Y : CMatrix m} {a b : ℝ}

theorem separated (u v : Link t i j (1/32)) (hm : hsNorm X^2 = t.scale i j)
    (hu : hsNorm (u.U-X)^2 ≤ 2*(1/32)*t.scale i j)
    (hv : hsNorm (v.U-Y)^2 ≤ 2*(1/32)*t.scale i j) :
    normalizedTrace (star X * Y) ≠ 0 := by
  intro ho
  have hm' := t.scale_pos i j
  have hn : hsNorm v.U^2 ≤ t.scale i j := v.small.trans (le_max_right _ _)
  have hq := matrixOrthogonal_close_pairing_sq X Y u.U v.U (1/64) (t.scale i j)
    (by norm_num) hm'.le ho hm.le hn (by linarith only [hu]) (by linarith only [hv])
  have hlow := matrixPartialIsometries_overlap_mass (t.projection i) u.target v.target u.final v.final
  have hmass : 7/8*t.scale i j ≤ hsNorm (star u.U*v.U)^2 := by
    have hi : (normalizedTrace (t.E i)).re ≤ t.scale i j := le_max_left _ _
    linarith only [u.full,v.full,hi,hlow]
  have hscalar : ‖normalizedTrace (star u.U*v.U)‖^2 / mass (t.E j) ≤ 4/15*t.scale i j := by
    apply (div_le_iff₀ (t.pos j)).mpr
    have h : (1-2*(1/32))*t.scale i j ≤ mass (t.E j) := u.full.trans u.small
    linarith only [hq,mul_le_mul_of_nonneg_left h hm'.le]
  have he := product t (star u.U) v.U (by rw [matrixOpNorm_star]; exact u.norm) v.norm
  rw [matrixChannelEnergy_star] at he
  have hd := diagonal t j (star u.U*v.U)
    (by rw [← mul_assoc]; congr 1
        simpa only [star_mul,(t.projection j).isSelfAdjoint.star_eq] using congrArg star u.right)
    (by rw [mul_assoc,v.right])
  linarith only [hmass,hscalar,he,hd,u.energy,v.energy,hm']

end
end MIPStar.Connes.ShortPole
