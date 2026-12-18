module

public import Connes.CommonCut.Schedule

@[expose] public section
/-! The plateau proof of Wide.Terminal only needs bounds at the endpoint. -/
namespace MIPStar.Connes.CommonCut
open Wide (plateau plateau_upper plateau_lower plateau_energy Candidate outside candidate_of_test)
open ThomGame.Analysis
open Survey (product_sq)
open Permit (Allowance)
open Aperture (order_norm compare_lower compare_upper)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {S y : CMatrix d} {β γ η ν ρ : ℝ}

variable (sch : Schedule γ β ν η ρ) (c : Channel U β)
include sch c

theorem plateau_distance (hs : 0 ≤ S)
    (hc : matrixCoordinateEnergy U (CFC.sqrt S) ≤ 6*η) :
    hsNorm (plateau S - c.F (plateau S)) ≤ γ/2048 := by
  have hz := (matrixClosedLowSpectralCut_isStarProjection S (1/1024)).nonneg.trans
    (plateau_lower hs)
  have hx := (plateau_upper hs).trans (matrixClosedLowSpectralCut_isStarProjection _ _).le_one
  have hn : matrixOpNorm (plateau S) ≤ 1 :=
    order_norm hz hx
  refine (c.defect.distance _ hn).trans ?_
  rw [Refine.gap_inverse]
  have he : 1024 * Real.sqrt (matrixCoordinateEnergy U (plateau S)) ≤ γ/4096 := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1024), ←Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨div_nonneg sch.rad.le (by norm_num),
      (mul_le_mul_of_nonneg_left ((plateau_energy U S).trans
        (mul_le_mul_of_nonneg_left hc (sq_nonneg _))) (sq_nonneg _)).trans sch.terminal⟩
  linarith only [he,sch.terminal_error,sch.rad]

theorem terminal_bound [NeZero d] [NeZero h] (k : Allowance d ρ)
    (hs : 0 ≤ S) (hc : matrixCoordinateEnergy U (CFC.sqrt S) ≤ 6*η)
    (hstop : ¬∃ q, Candidate U k S q) :
    (normalizedTrace (matrixClosedLowSpectralCut S (1/1024))).re ≤ γ/4 := by
  let X := plateau S
  let Y := c.F X
  have hx : 0 ≤ X := (matrixClosedLowSpectralCut_isStarProjection S (1/1024)).nonneg.trans
    (plateau_lower hs)
  have hx1 : X ≤ 1 := (plateau_upper hs).trans (matrixClosedLowSpectralCut_isStarProjection _ _).le_one
  have hn : matrixOpNorm X ≤ 1 := order_norm hx hx1
  have hy : 0 ≤ Y := c.pos _ hx
  have hy1 : Y ≤ 1 := by
    have ht := c.pos _ (sub_nonneg.mpr hx1)
    rwa [map_sub,c.unital,sub_nonneg] at ht
  have hd : hsNorm (X-Y) ≤ γ/2048 := plateau_distance sch c hs hc
  obtain ⟨t,ht,hE⟩ := exists_matrixSpectralCut_energy_le hy.isSelfAdjoint.isHermitian U
    (1/4) (3/4) (by norm_num)
  rw [show (2:ℝ)*(3/4-1/4)=1 by norm_num,div_one] at hE
  let y := matrixSpectralCut Y t
  have hp : IsStarProjection y := matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian t
  by_contra! hl
  have hm : γ/8 ≤ (normalizedTrace y).re := by
    have h := compare_lower (matrixClosedLowSpectralCut_isStarProjection _ _)
      (plateau_lower hs) hy hy1 ht.2
    change _ ≤ (normalizedTrace y).re + 4*hsNorm (X-Y) at h
    linarith only [h,hd,hl,sch.rad]
  have hp0 : 0 < (normalizedTrace y).re := (div_pos sch.rad (by norm_num)).trans_le hm
  have hlim := mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (1/2)^32)
  have hby := normalizedTrace_mul_re_mono k.pos hp.le_one
  rw [mul_one] at hby
  have ho : (normalizedTrace (outside S*y)).re ≤ 1/16*(normalizedTrace y).re := by
    refine (compare_upper (matrixClosedLowSpectralCut_isStarProjection _ _)
      (plateau_upper hs) hy ht.1).trans ?_
    change 4*hsNorm (X-Y) ≤ _
    linarith only [hm,hd,sch.rad]
  obtain ⟨q,hq,_⟩ := candidate_of_test k hp hp0 (hby.trans (k.small.trans (sch.defect.trans hlim))) ho
    (hE.trans ((c.defect.energy X hn).trans (sch.terminal_error.trans hlim)))
  exact hstop ⟨q,hq⟩

end MIPStar.Connes.CommonCut
