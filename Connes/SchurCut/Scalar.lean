module

public import Connes.SchurCut.Cut
public import Connes.Occupied.Coverage

@[expose] public section
/-!
# Charge a soft cut by the resolvent of its retained mass

Pointwise on the spectrum the Schur multiplier k/(2−k) is bounded
by 8/5 times the clipped weight, where k = min(x²,3(x−s)₊²).
-/
namespace MIPStar.Connes.SchurCut
open ThomGame.Analysis
open Refine (cap)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ} {D : CMatrix d} {x s : ℝ}

theorem price (hx : 0 ≤ x) (hu : x*x ≤ 1) (hs : s ≤ 1/16) :
    (1 - 1/2 * high s x)⁻¹ - 1 ≤ 8/5 * (max (x-s) 0 * max (x-s) 0) := by
  let u := max (x-s) 0
  have h1 : high s x ≤ x*x := min_le_left _ _
  have h2 : high s x ≤ 3*(u*u) := min_le_right _ _
  have hp : 0 < 1 - 1/2 * high s x := by linarith only [h1,hu]
  rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hp]
  change 1 ≤ (8/5*(u*u)+1)*(1-1/2*high s x)
  have hn := mul_self_nonneg u
  rcases le_total x (1/4) with h|h
  · have hk : high s x ≤ 1/16 :=
      h1.trans ((mul_self_le_mul_self hx h).trans (by norm_num))
    linarith only [h2,mul_le_mul_of_nonneg_right hk hn,hn]
  have ht : x-s ≤ u := le_max_left _ _
  rcases le_total x (1/2) with l|l
  · have hk : high s x ≤ 1/4 :=
      h1.trans ((mul_self_le_mul_self hx l).trans (by norm_num))
    have hm := mul_self_le_mul_self (by positivity : 0 ≤ 3/4*x)
      (by linarith only [h,hs,ht] : 3/4*x ≤ u)
    linarith only [h1,hm,mul_le_mul_of_nonneg_right hk hn,hn]
  have hm := mul_self_le_mul_self (by positivity : 0 ≤ 7/8*x)
    (by linarith only [l,hs,ht] : 7/8*x ≤ u)
  linarith only [h1,hm,mul_le_mul_of_nonneg_right (h1.trans hu) hn,hn]

def inverse (D : CMatrix d) (s : ℝ) : CMatrix d :=
  cfc (fun x : ℝ => (1 - 1/2 * high s x)⁻¹) D

theorem high_le (hd : 0 ≤ D) (hu : D*D ≤ 1) (hx : x ∈ spectrum ℝ D) : x*x ≤ 1 := by
  have ht : cfc (fun x : ℝ => x*x) D ≤ 1 := by
    rw [cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ D hd.isSelfAdjoint]
    exact hu
  exact (cfc_le_one_iff _ D (D.finite_real_spectrum.continuousOn _) hd.isSelfAdjoint).mp ht x hx

theorem denominator (hd : 0 ≤ D) (hu : D*D ≤ 1) (hx : x ∈ spectrum ℝ D) (s : ℝ) :
    0 < 1 - 1/2 * high s x := by
  have hh : high s x ≤ 1 := (min_le_left _ _).trans (high_le hd hu hx)
  linarith only [hh]

theorem inverse_nonneg (hd : 0 ≤ D) (hu : D*D ≤ 1) (s : ℝ) : 0 ≤ inverse D s := by
  unfold inverse
  exact cfc_nonneg fun _ hx => inv_nonneg.mpr (denominator hd hu hx s).le

theorem inverse_id (hd : 0 ≤ D) (hu : D*D ≤ 1) (s : ℝ) :
    (1 - (1/2:ℝ) • keep D s) * inverse D s = 1 := by
  have he : cfc (fun x : ℝ => 1 - 1/2 * high s x) D = 1 - (1/2:ℝ) • keep D s := by
    rw [cfc_sub (fun _ => 1) _ D (D.finite_real_spectrum.continuousOn _)
      (D.finite_real_spectrum.continuousOn _),cfc_const_one ℝ D hd.isSelfAdjoint,
      cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),keep]
  rw [←he,inverse,←cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)]
  refine Eq.trans ?_ (cfc_const_one ℝ D hd.isSelfAdjoint)
  apply cfc_congr
  intro x hx
  exact mul_inv_cancel₀ (denominator hd hu hx s).ne'

theorem inverse_le (hd : 0 ≤ D) (hu : D*D ≤ 1) (hs : s ≤ 1/16) :
    inverse D s - 1 ≤ (8/5:ℝ) • (cap D s * cap D s) := by
  have h (x : ℝ) (hx : x ∈ spectrum ℝ D) :
      (1 - 1/2 * high s x)⁻¹ - 1 ≤ 8/5 * (max (x-s) 0 * max (x-s) 0) :=
    price (spectrum_nonneg_of_nonneg hd hx) (high_le hd hu hx) hs
  have he := cfc_mono (a:=D) h (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)
  rw [cfc_sub _ (fun _ => 1) D (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _),cfc_const_one ℝ D hd.isSelfAdjoint,
    cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)] at he
  exact he

end
end MIPStar.Connes.SchurCut
