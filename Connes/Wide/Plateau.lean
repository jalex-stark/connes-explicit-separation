module

public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.RootCover.Variance
public import Connes.SmoothCover.Mass

@[expose] public section
/-!
# Smooth terminal test

Use a piecewise linear function on the square root of the accumulated
matrix. Its value lies between the two closed low spectral cuts.
-/
namespace MIPStar.Connes.Wide

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {S X Y Z : CMatrix d} {β γ η : ℝ}

def fall (x : ℝ) : ℝ := max (min (2 - 8*x) 1) 0

theorem fall_lipschitz (x y : ℝ) : |fall x - fall y| ≤ 8 * |x-y| := by
  unfold fall
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  rw [show 2-8*x-(2-8*y) = -(8*(x-y)) by ring,abs_neg,abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 8)]

def plateau (S : CMatrix d) := cfc fall (CFC.sqrt S)

theorem plateau_id (hs : 0 ≤ S) :
    plateau S = cfc (fun x => fall (Real.sqrt x)) S := by
  rw [plateau,matrix_sqrt_eq_cfc_real hs,←cfc_comp' fall Real.sqrt S
    ((S.finite_real_spectrum.image Real.sqrt).continuousOn _)
    (S.finite_real_spectrum.continuousOn _) hs.isSelfAdjoint]

theorem plateau_lower (hs : 0 ≤ S) :
    matrixClosedLowSpectralCut S (1/1024) ≤ plateau S := by
  rw [plateau_id hs,matrixClosedLowSpectralCut]
  apply cfc_mono _ (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _)
  intro x _
  split_ifs with hx
  · have hg : Real.sqrt x ≤ 1/32 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by
      linarith only [hx.2]⟩)
    exact le_max_of_le_left (le_min (by linarith only [hg]) le_rfl)
  exact le_max_right _ _

theorem plateau_upper (hs : 0 ≤ S) :
    plateau S ≤ matrixClosedLowSpectralCut S (1/16) := by
  rw [plateau_id hs,matrixClosedLowSpectralCut]
  apply cfc_mono _ (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _)
  intro x hx
  split_ifs with h
  · exact max_le (min_le_right _ _) (by norm_num)
  have hx0 := spectrum_nonneg_of_nonneg hs hx
  have hg : 1/4 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0).mpr (by
    have ht : 1/16 < x := lt_of_not_ge fun hh => h ⟨hx0,hh⟩
    linarith only [ht])
  exact max_le (min_le_of_left_le (by linarith only [hg])) le_rfl

theorem plateau_energy (U : Fin h → UnitaryMatrix d) (S : CMatrix d) :
    matrixCoordinateEnergy U (plateau S) ≤
      8^2 * matrixCoordinateEnergy U (CFC.sqrt S) :=
  matrixCoordinateEnergy_cfc_le U (CFC.sqrt_nonneg S).isSelfAdjoint.isHermitian
    fall (by norm_num) fall_lipschitz

end
end MIPStar.Connes.Wide
