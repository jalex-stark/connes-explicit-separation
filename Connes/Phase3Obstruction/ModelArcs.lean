import Connes.Phase3Obstruction.ModelWalk

/-!
Averaging the shorter arc. The CarryWalk potential changes have
mean zero in the central digit, separately for each power. Thus
there is no cross term between the walk length and the potential.
-/
namespace MIPStar.Connes.Phase3Obstruction.Model
open AltPort Crown Crown.Grid FiveSharp Weighted Accel Finset
open Skew (account spread)
set_option maxHeartbeats 520000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {x y : UnitaryMatrix d}

def delta (n j k : F) : ℝ :=
  (if n.val ≤ 9 then (254:ℝ) else -254) * (account j k - account j (k-n*j))
def arcX (n : F) : ℝ := 21450 * arc n + 1000
def arcY (n : F) : ℝ := 4590 * arc n + 1000
def sectionCost (n j k : F) : ℝ := arcX n + delta n j k

theorem forward (p : Section D ε x y) (n i j k : F) :
    WeightedNear D ((21450 * arc n + 600 + delta n j k)*ε) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D ((4590 * arc n + 600)*ε) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have u := walk p n.val i j k
    rw [ZMod.natCast_zmod_val] at u
    rw [arc,min_eq_left (by omega),delta,if_pos hn]
    exact ⟨u.1.mono (by linarith only [p.pos]),u.2.mono (by linarith only [p.pos])⟩
  have a := (walk p (-n).val (i+n) j (k-n*j)).1.symm.right (x^(-n).val)⁻¹
  have b := (walk p (-n).val i (j+n) k).2.symm.right (y^(-n).val)⁻¹
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, neg_mul, sub_neg_eq_add, sub_add_cancel,
    mul_inv_cancel_right,disp_inv] at a
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, mul_inv_cancel_right, disp_inv] at b
  have neg : (-n).val = 19-n.val := by
    rw [ZMod.neg_val,if_neg (by intro h; subst n; norm_num at hn)]
  rw [arc,min_eq_right (by omega),← neg,delta,if_neg hn]
  exact ⟨(((Carry.complement p.ox n).left _).trans a).mono
      (by linarith only [disp_digit p.dx (-n),p.pos]),
    (((Carry.complement p.oy n).left _).trans b).mono
      (by linarith only [disp_digit p.dy (-n),p.pos])⟩

theorem arcBounds (p : Section D ε x y) (n i j k : F) :
    WeightedNear D (sectionCost n j k*ε) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (arcY n*ε) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (sectionCost n j (k+n*j)*ε) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (arcY n*ε) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have u := forward p n i j k
  have a := (forward p n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (forward p n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  unfold sectionCost arcX arcY
  exact ⟨u.1.mono (by linarith only [p.pos]),u.2.mono (by linarith only [p.pos]),
    a.mono (by linarith only [p.pos,disp_digit p.dx n]),
    b.mono (by linarith only [p.pos,disp_digit p.dy n])⟩

#print axioms arcBounds
end
end MIPStar.Connes.Phase3Obstruction.Model
