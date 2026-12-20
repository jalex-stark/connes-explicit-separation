import Connes.Phase3Obstruction.DawnDigit

/-! Sum the centered charges and take the shorter representative
of each horizontal step. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open Crown Crown.Grid AltPort FiveSharp Weighted Accel Finset ConnesSeven
open Atlas (Section complement)
open Compass (weight center advance)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {a b v h o : ℝ}

def delta (b v h o : ℝ) (n j k : F) :=
  (if n.val ≤ 9 then (1:ℝ) else -1) * (bank b v h o j k-bank b v h o j (k-n*j))

variable (p : Section D x y a b v h o)
include p

theorem walk (n : ℕ) (i j k : F) :
    WeightedNear D (roll a b v h o j*n+bank b v h o j k-bank b v h o j (k-n*j)+a*weight n j k)
      (word (head x y) y i j k*x^n) (word (head x y) y (i+n) j (k-n*j)) := by
  unfold Compass.weight
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero,zero_add,
      sub_self,range_zero,sum_empty]
    exact .refl _ _
  | succ n ih =>
    have m := (ih.right x).trans (shift p (i+n) j (k-n*j))
    simp only [add_mul,one_mul,←sub_sub] at m
    simp only [pow_succ,←mul_assoc (word (head x y) y i j k),Nat.cast_succ,add_mul,
      one_mul,←add_assoc,←sub_sub,sum_range_succ]
    exact m.mono (by linarith only [p.dx])

theorem forward (n i j k : F) :
    WeightedNear D (roll a b v h o j*arc n+o+36*v+delta b v h o n j k+a*advance n j k)
      (word (head x y) y i j k*x^n.val) (word (head x y) y (i+n) j (k-n*j)) := by
  by_cases hn : n.val ≤ 9
  · have u := walk p n.val i j k
    rw [ZMod.natCast_zmod_val] at u
    rw [arc,min_eq_left (by omega),delta,Compass.advance,if_pos hn,if_pos hn]
    exact u.mono (by linarith only [p.ox.pos,p.hv])
  have f := (walk p (-n).val (i+n) j (k-n*j)).symm.right (x^(-n).val)⁻¹
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right,neg_mul,sub_neg_eq_add,sub_add_cancel,
    mul_inv_cancel_right,disp_inv] at f
  have neg : (-n).val = 19-n.val := by
    rw [ZMod.neg_val,if_neg (by intro h; subst n; norm_num at hn)]
  rw [arc,min_eq_right (by omega),←neg,delta,Compass.advance,if_neg hn,if_neg hn]
  exact (((complement p.ox n).left _).trans f).mono
    (by linarith only [disp_digit p.dx (-n),p.ox.pos,p.hv])

#print axioms forward
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide
