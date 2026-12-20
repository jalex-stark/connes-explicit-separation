import Connes.Phase3Obstruction.DawnPanelRate

/-! In the three commuting panels no central variable appears in
the section. Use the shorter representative for both exponents. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
open Atlas (complement)
noncomputable section
set_option maxHeartbeats 870000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {o μ e : ℝ}

def flatStep (e μ : ℝ) (j : F) := (e+6*μ)*arc j+2*μ
def flatBase (μ o : ℝ) := 180*μ+4*o

variable (dx : disp x D ≤ μ) (dy : disp y D ≤ μ)
  (ox : WeightedNear D o (x^19) 1) (oy : WeightedNear D o (y^19) 1)
  (f : WeightedNear D e (ck x y) 1)
include f dx dy oy

theorem commuteFlat (n j : F) :
    WeightedNear D (flatStep e μ j*n.val+72*μ+2*o) (y^j.val*x^n.val) (x^n.val*y^j.val) := by
  by_cases h : j.val ≤ 9
  · unfold flatStep
    rw [arc,min_eq_left (by omega)]
    exact (Atlas.commuteFlat dx dy f n j).mono (by unfold Atlas.flatStep;linarith only [(disp_pos _ _).trans dx,oy.pos])
  have v := ((Atlas.commuteFlat dx dy f n (-j)).left (y^(-j).val)⁻¹).right (y^(-j).val)⁻¹
  rw [inv_mul_cancel_left,←mul_assoc (y^(-j).val)⁻¹,mul_inv_cancel_right,disp_inv] at v
  have s := complement oy j
  have a := ((s.right _).trans v.symm).trans (s.symm.left (x^n.val))
  have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val,if_neg (by intro t;subst j;norm_num at h)]
  unfold flatStep
  rw [arc,min_eq_right (by omega),←neg]
  apply a.mono
  unfold Atlas.flatStep
  linarith only [disp_digit dx n,disp_digit dy (-j)]

include ox
theorem direct (n i j : F) :
    WeightedNear D (flatStep e μ j*n.val+108*μ+3*o) (x^i.val*y^j.val*x^n.val)
      (x^(i+n).val*y^j.val) := by
  have t := (commuteFlat dx dy oy f n j).left (x^i.val)
  rw [←mul_assoc,←mul_assoc] at t
  exact (t.trans ((ox.add_exponents i n).right (y^j.val))).mono (by linarith only [disp_digit dy j])

theorem flatForward (n i j : F) :
    WeightedNear D (flatStep e μ j*arc n+144*μ+4*o) (x^i.val*y^j.val*x^n.val)
      (x^(i+n).val*y^j.val) := by
  by_cases hn : n.val ≤ 9
  · rw [arc,min_eq_left (by omega)]
    exact (direct dx dy ox oy f n i j).mono (by linarith only [(disp_pos _ _).trans dx,ox.pos])
  have v := (direct dx dy ox oy f (-n) (i+n) j).symm.right (x^(-n).val)⁻¹
  rw [add_neg_cancel_right,mul_inv_cancel_right,disp_inv] at v
  have neg : (-n).val = 19-n.val := by rw [ZMod.neg_val,if_neg (by intro z;subst n;norm_num at hn)]
  rw [arc,min_eq_right (by omega),←neg]
  exact (((complement ox n).left _).trans v).mono (by linarith only [disp_digit dx (-n)])

theorem flatBoth (n i j : F) :
    WeightedNear D (flatStep e μ j*arc n+flatBase μ o) (x^i.val*y^j.val*x^n.val)
        (x^(i+n).val*y^j.val) ∧
    WeightedNear D (flatStep e μ j*arc n+flatBase μ o) (x^i.val*y^j.val*(x^n.val)⁻¹)
        (x^(i-n).val*y^j.val) := by
  have u := flatForward dx dy ox oy f n i j
  have a := (flatForward dx dy ox oy f n (i-n) j).symm.right (x^n.val)⁻¹
  rw [sub_add_cancel,mul_inv_cancel_right,disp_inv] at a
  unfold flatBase
  exact ⟨u.mono (by linarith only [(disp_pos _ _).trans dx]),a.mono (by linarith only [disp_digit dx n])⟩

#print axioms flatBoth
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide
