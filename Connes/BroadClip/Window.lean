module

public import Connes.SchurCut.Assemble

@[expose] public section
/-!
# Overlapping scalar windows

R is zero on the upper cut at b. T is supported on the upper cut at a.
Between these levels their squared sum dominates one.
-/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h : ℕ} {a b k x y s : ℝ} {Z P S : CMatrix d}

def clip (x : ℝ) := min 1 (max x 0)

theorem clip_lower (x : ℝ) : 0 ≤ clip x := le_min zero_le_one (le_max_right _ _)

theorem clip_upper (x : ℝ) : clip x ≤ 1 := min_le_left _ _

theorem clip_le (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  unfold clip
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact abs_nonneg _
  exact abs_max_sub_max_le_abs _ _ _

theorem overlap (h : 3/2 ≤ x + y) : 1 ≤ clip x * clip x + clip y * clip y := by
  rcases le_total 1 x with u|u
  · have hx : clip x = 1 := min_eq_left (le_max_of_le_left u)
    rw [hx,one_mul]; exact le_add_of_nonneg_right (mul_self_nonneg _)
  rcases le_total 1 y with v|v
  · have hy : clip y = 1 := min_eq_left (le_max_of_le_left v)
    rw [hy,one_mul]; exact le_add_of_nonneg_left (mul_self_nonneg _)
  rw [clip,clip,max_eq_left (by linarith only [v,h] : 0 ≤ x),
    max_eq_left (by linarith only [u,h] : 0 ≤ y),min_eq_right u,min_eq_right v]
  linarith only [sq_nonneg (x-y),mul_self_le_mul_self (show (0:ℝ) ≤ 3/2 by norm_num) h]

def upper (Z : CMatrix d) (a k : ℝ) := cfc (fun x => clip (k*(x-a))) Z

def lower (Z : CMatrix d) (b k : ℝ) := cfc (fun x => clip (k*(b-x))) Z

theorem window_energy (U : Fin h → UnitaryMatrix d) (hz : 0 ≤ Z) (hk : 0 ≤ k) (a b : ℝ) :
    matrixCoordinateEnergy U (upper Z a k) ≤ k^2 * matrixCoordinateEnergy U Z ∧
    matrixCoordinateEnergy U (lower Z b k) ≤ k^2 * matrixCoordinateEnergy U Z := by
  unfold upper lower
  constructor
  · refine matrixCoordinateEnergy_cfc_le U hz.isSelfAdjoint.isHermitian _ hk ?_
    intro x y
    refine (clip_le _ _).trans ?_
    rw [←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg hk]
  refine matrixCoordinateEnergy_cfc_le U hz.isSelfAdjoint.isHermitian _ hk ?_
  intro x y
  refine (clip_le _ _).trans ?_
  rw [←mul_sub,show b-x-(b-y) = y-x by ring,abs_mul,abs_of_nonneg hk,abs_sub_comm]

theorem window_positive (hz : 0 ≤ Z) (a b k : ℝ) :
    0 ≤ upper Z a k ∧ upper Z a k ≤ 1 ∧ 0 ≤ lower Z b k ∧ lower Z b k ≤ 1 := by
  unfold upper lower
  refine ⟨cfc_nonneg (fun x _ => clip_lower _),?_,cfc_nonneg (fun x _ => clip_lower _),?_⟩
  all_goals
    apply (cfc_le_one_iff _ Z (Z.finite_real_spectrum.continuousOn _) hz.isSelfAdjoint).mpr
    intro x _
    exact clip_upper _

theorem window_bound (hz : 0 ≤ Z) (hab : 3/2 ≤ k*(b-a)) :
    1 - upper Z a k * upper Z a k ≤ lower Z b k * lower Z b k := by
  rw [sub_le_iff_le_add]
  have h (x : ℝ) (_ : x ∈ spectrum ℝ Z) :
      1 ≤ clip (k*(b-x))*clip (k*(b-x)) + clip (k*(x-a))*clip (k*(x-a)) := by
    apply overlap
    rwa [←mul_add,sub_add_sub_cancel]
  have ht := cfc_mono (a:=Z) h (Z.finite_real_spectrum.continuousOn _)
    (Z.finite_real_spectrum.continuousOn _)
  rw [cfc_const_one ℝ Z hz.isSelfAdjoint,cfc_add Z _ _ (Z.finite_real_spectrum.continuousOn _)
    (Z.finite_real_spectrum.continuousOn _),cfc_mul _ _ Z (Z.finite_real_spectrum.continuousOn _)
      (Z.finite_real_spectrum.continuousOn _),cfc_mul _ _ Z (Z.finite_real_spectrum.continuousOn _)
      (Z.finite_real_spectrum.continuousOn _)] at ht
  exact ht

theorem upper_bound (Z : CMatrix d) (hk : 0 ≤ k) (a : ℝ) :
    upper Z a k * upper Z a k ≤ matrixSpectralCut Z a := by
  have h (x : ℝ) (_ : x ∈ spectrum ℝ Z) :
      clip (k*(x-a))*clip (k*(x-a)) ≤ spectralStep a x := by
    by_cases hx : a ≤ x
    · rw [spectralStep,ite_eq_left hx]
      exact (mul_le_of_le_one_left (clip_lower _) (clip_upper _)).trans (clip_upper _)
    rw [spectralStep,ite_eq_right hx,clip,max_eq_right
      (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr (le_of_not_ge hx))),
      min_eq_right zero_le_one,mul_zero]
  have ht := cfc_mono (a:=Z) h (Z.finite_real_spectrum.continuousOn _)
    (Z.finite_real_spectrum.continuousOn _)
  rw [cfc_mul _ _ Z (Z.finite_real_spectrum.continuousOn _)
    (Z.finite_real_spectrum.continuousOn _)] at ht
  exact ht

theorem lower_zero (Z : CMatrix d) (hk : 0 ≤ k) (ht : b ≤ s) :
    lower Z b k * matrixSpectralCut Z s = 0 := by
  rw [lower,matrixSpectralCut,←cfc_mul _ _ Z (Z.finite_real_spectrum.continuousOn _)
    (Z.finite_real_spectrum.continuousOn _)]
  refine Eq.trans ?_ (cfc_zero ℝ Z)
  apply cfc_congr
  intro x _
  change clip (k*(b-x)) * spectralStep s x = 0
  by_cases hx : s ≤ x
  · rw [clip,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr (ht.trans hx))),
      min_eq_right zero_le_one,zero_mul]
  rw [spectralStep,ite_eq_right hx,mul_zero]

end
end MIPStar.Connes.BroadClip
