module

public import Connes.DriftFlow
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-!
# Smooth centered block heights

The function used below is the hyperbolic tangent. Its rational
form in exp x gives a sharp comparison with the one-sided loss
drop x y = max(0,1-exp(y−x)).
-/
namespace MIPStar.Connes.Inset

open Finset Real
open ConnesDrift (drop drop_nonneg drop_one)
noncomputable section

variable {x y : ℝ}

def curve (x : ℝ) := (exp x^2-1)/(exp x^2+1)

theorem bounded (x : ℝ) : -1 ≤ curve x ∧ curve x ≤ 1 := by
  unfold curve
  have hp : 0 < exp x^2+1 := by positivity
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [sq_nonneg (exp x)]

theorem curve_mono (h : y ≤ x) : curve y ≤ curve x := by
  unfold curve
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ (exp_pos y).le (exp_le_exp.mpr h) 2]

theorem at_zero : curve 0 = 0 := by norm_num [curve]

theorem compare_aux {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    let u := (a^2-1)/(a^2+1)
    let v := (b^2-1)/(b^2+1)
    (1+b/a)*(u-v) ≤ 2*(1-b/a) ∧ (1-u*v)*(1-b/a) ≤ u-v := by
  have ha := hb.trans_le h
  dsimp only
  constructor
  · field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (a*b-1))]
  field_simp
  linarith only [mul_nonneg hb.le (sq_nonneg (a-b))]

theorem compare (h : y ≤ x) (c : ℝ) :
    let u := curve (x-c)
    let v := curve (y-c)
    (2-drop x y)*(u-v) ≤ 2*drop x y ∧ (1-u*v)*drop x y ≤ u-v := by
  have hg := compare_aux (exp_pos (y-c)) (exp_le_exp.mpr (sub_le_sub_right h c))
  dsimp only [curve] at hg ⊢
  have hd : drop x y = 1-exp (y-c)/exp (x-c) := by
    rw [← exp_sub,sub_sub_sub_cancel_right,drop]
    exact max_eq_right (sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr h)))
  rw [hd,show 2-(1-exp (y-c)/exp (x-c)) = 1+exp (y-c)/exp (x-c) by ring]
  exact hg

theorem centre {I : Type*} [Fintype I] (m x : I → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ c : ℝ, ∑ i, m i * curve (x i-c) = 0 := by
  let b := ∑ i, |x i|
  have hb : 0 ≤ b := by unfold b; positivity
  have hl (i : I) : |x i| ≤ b :=
    single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ i)
  let f : ℝ → ℝ := fun c => ∑ i, m i * curve (x i-c)
  have hf : Continuous f := by unfold f curve; fun_prop (disch:=intro z; positivity)
  have hneg : 0 ≤ f (-b) := by
    apply sum_nonneg
    intro i _
    have hx : 0 ≤ x i - -b := by linarith only [hl i,neg_le_abs (x i)]
    exact mul_nonneg (hm _) (at_zero.symm.trans_le (curve_mono hx))
  have hpos : f b ≤ 0 := by
    apply sum_nonpos
    intro i _
    have hx : x i - b ≤ 0 := sub_nonpos.mpr ((le_abs_self _).trans (hl i))
    exact mul_nonpos_of_nonneg_of_nonpos (hm _) ((curve_mono hx).trans_eq at_zero)
  obtain ⟨c,_,hc⟩ := intermediate_value_Icc' (neg_le_self hb) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f b) (f (-b)) from ⟨hpos,hneg⟩)
  exact ⟨c,hc⟩

end
end MIPStar.Connes.Inset
