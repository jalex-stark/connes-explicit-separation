module

public import Connes.RootCover.Variance
public import Connes.SmoothCover.Mass

@[expose] public section
/-! Bound the spectral mass below a soft cut by unused rank. -/
namespace MIPStar.Connes.Occupied
open ThomGame.Analysis
open Refine (cap cap_pos)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ} {D : CMatrix d} {x s : ℝ}

def high (s x : ℝ) : ℝ := min (x*x) (5*(max (x-s) 0*max (x-s) 0))

theorem scalar (hx : 0 ≤ x) (hu : x*x ≤ 1) (hs : 0 ≤ s) (hb : s ≤ 1/8) :
    x*x + 4/3*s^2*(x*x) ≤ high s x + 4/3*s^2*(if x = 0 then 0 else 1) := by
  by_cases hz : x = 0
  · simp [hz,high,hs]
  rw [ite_eq_right hz,mul_one,high,← min_add_add_right]
  apply le_min
  · exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hu)
  rcases le_total x (1/4) with h|h
  · have hs' : 4/3*s^2*(x*x) ≤ 4/3*s^2*(1/4*(1/4)) :=
      mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx h) (by positivity)
    rcases le_total (x-s) 0 with k|k
    · rw [max_eq_right k]
      linarith only [hs',mul_self_le_mul_self hx (sub_nonpos.mp k),sq_nonneg s]
    rw [max_eq_left k]
    linarith only [hs',sq_nonneg (4*x-5*s)]
  have hm : x/2 ≤ max (x-s) 0 := le_trans (by linarith only [h,hb]) (le_max_left _ _)
  have ht := mul_self_le_mul_self (by positivity : 0 ≤ x/2) hm
  exact add_le_add (by linarith only [ht,sq_nonneg x]) (mul_le_of_le_one_right (by positivity) hu)

def keep (D : CMatrix d) (s : ℝ) : CMatrix d := cfc (high s) D

theorem keep_pos (D : CMatrix d) (s : ℝ) : 0 ≤ keep D s := by
  unfold keep
  exact cfc_nonneg fun x _ => le_min (mul_self_nonneg _) (mul_nonneg (by norm_num) (mul_self_nonneg _))

theorem keep_le (hd : 0 ≤ D) (s : ℝ) : keep D s ≤ D*D := by
  have h (x : ℝ) (_ : x ∈ spectrum ℝ D) : high s x ≤ x*x := min_le_left _ _
  have he := cfc_mono (a:=D) h (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)
  rw [cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ D hd.isSelfAdjoint] at he
  exact he

theorem keep_bound (D : CMatrix d) (s : ℝ) : keep D s ≤ (5:ℝ) • (cap D s * cap D s) := by
  have h (x : ℝ) (_ : x ∈ spectrum ℝ D) : high s x ≤ 5*(max (x-s) 0*max (x-s) 0) :=
    min_le_right _ _
  have he := cfc_mono (a:=D) h (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)
  rw [cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)] at he
  exact he

theorem kept (hd : 0 ≤ D) (hu : D*D ≤ 1) (hs : 0 ≤ s) (hb : s ≤ 1/8) :
    D*D + (4/3*s^2:ℝ) • (D*D) ≤ keep D s + (4/3*s^2:ℝ) • matrixRealSupport D := by
  have h (x : ℝ) (hx : x ∈ spectrum ℝ D) :
      x*x + 4/3*s^2*(x*x) ≤ high s x + 4/3*s^2*(if x = 0 then 0 else 1) := by
    have hu' : cfc (fun x : ℝ => x*x) D ≤ 1 := by
      rw [cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
        cfc_id' ℝ D hd.isSelfAdjoint]
      exact hu
    exact scalar (spectrum_nonneg_of_nonneg hd hx)
      ((cfc_le_one_iff (fun x : ℝ => x*x) D (D.finite_real_spectrum.continuousOn _) hd.isSelfAdjoint).mp hu' x hx) hs hb
  have he := cfc_mono (a:=D) h (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)
  rw [cfc_add D _ _ (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_add D (high s) _ (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ D hd.isSelfAdjoint] at he
  exact he

end
end MIPStar.Connes.Occupied
