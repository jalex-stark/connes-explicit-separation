module

public import Connes.BroadClip.Window

@[expose] public section
/-! Push a spectral projection through a larger support, losing no width. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ} {a k s : ℝ} {Z P S X : CMatrix d}

theorem support (hp : IsStarProjection P) (ht : IsStarProjection S)
    (hs : 0 < s) (h : s • P ≤ S) : P ≤ S := by
  have hz : (1-S) * S = 0 := by rw [sub_mul,one_mul,ht.isIdempotentElem.eq,sub_self]
  have hc := star_left_conjugate_le_conjugate h (1-S)
  rw [ht.one_sub.isSelfAdjoint.star_eq,hz,zero_mul,mul_smul_comm,smul_mul_assoc] at hc
  have hh : (1-S) * P * (1-S) ≤ 0 := by
    have ha := smul_le_smul_of_nonneg_left hc (inv_nonneg.mpr hs.le)
    rwa [inv_smul_smul₀ hs.ne',smul_zero] at ha
  have hl : P * (1-S) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    change star (P*(1-S)) * (P*(1-S)) = 0
    refine le_antisymm ?_ (star_mul_self_nonneg _)
    rw [star_mul,hp.isSelfAdjoint.star_eq,ht.one_sub.isSelfAdjoint.star_eq,←mul_assoc,
      mul_assoc (1-S) P,hp.isIdempotentElem.eq]
    exact hh
  rw [mul_sub,mul_one,sub_eq_zero] at hl
  exact (IsStarProjection.le_iff_mul_eq_left hp ht).mpr hl.symm

def pressed (Z : CMatrix d) (a k : ℝ) (X : CMatrix d) : CMatrix d :=
  upper Z a k * X * upper Z a k

theorem pressed_pos (hz : 0 ≤ Z) (hx : 0 ≤ X) (a k : ℝ) : 0 ≤ pressed Z a k X := by
  have hn := (window_positive hz a a k).1
  unfold pressed
  simpa only [hn.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hx (upper Z a k)

theorem pressed_le (hz : 0 ≤ Z) (hk : 0 ≤ k) (hx : X ≤ 1) (a : ℝ) :
    pressed Z a k X ≤ matrixSpectralCut Z a := by
  have hn := (window_positive hz a a k).1
  have ht := star_left_conjugate_le_conjugate hx (upper Z a k)
  rw [hn.isSelfAdjoint.star_eq,mul_one] at ht
  exact ht.trans (upper_bound Z hk a)

theorem pressed_cut (hz : 0 ≤ Z) (hk : 0 ≤ k) (hx : 0 ≤ X) (hu : X ≤ 1)
    (ha : 0 < a) (hs : 0 < s) :
    a • matrixSpectralCut (pressed Z a k X) s ≤ Z := by
  have hp := matrixSpectralCut_isStarProjection (pressed_pos hz hx a k).isSelfAdjoint.isHermitian s
  have ht := matrixSpectralCut_isStarProjection hz.isSelfAdjoint.isHermitian a
  have hl := support hp ht hs ((Refine.cut_scale (pressed_pos hz hx a k) hs).trans
    (pressed_le hz hk hu a))
  exact (smul_le_smul_of_nonneg_left hl ha.le).trans (Refine.cut_scale hz ha)

end
end MIPStar.Connes.BroadClip
