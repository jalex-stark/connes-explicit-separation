import Connes.Phase3Obstruction.Arcs
import Deprecated.Connes.Phase3Obstruction.Signs

/-! Declarations formerly in `Connes.Phase3Obstruction.Arcs` that no main theorem uses. -/

/-!
Averaging the shorter arc. The CarryWalk potential changes have
mean zero in the central digit, separately for each power. Thus
there is no cross term between the walk length and the potential.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid FiveSharp Weighted Accel Finset
open Skew (account spread)
set_option maxHeartbeats 520000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {x y : UnitaryMatrix d}

def delta (n j k : F) : ℝ :=
  (if n.val ≤ 9 then (1460:ℝ) else -1460) * (account j k - account j (k-n*j))
def arcX (n : F) : ℝ := 118000 * arc n + 1000
def arcY (n : F) : ℝ := 26100 * arc n + 1000
def sectionCost (n j k : F) : ℝ := arcX n + delta n j k

theorem forward (p : Section D ε x y) (n i j k : F) :
    WeightedNear D ((118000 * arc n + 600 + delta n j k)*ε) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D ((26100 * arc n + 600)*ε) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have u := Carry.walk p n.val i j k
    rw [ZMod.natCast_zmod_val] at u
    rw [arc,min_eq_left (by omega),delta,if_pos hn]
    exact ⟨u.1.mono (by linarith only [p.pos]),u.2.mono (by linarith only [p.pos])⟩
  have a := (Carry.walk p (-n).val (i+n) j (k-n*j)).1.symm.right (x^(-n).val)⁻¹
  have b := (Carry.walk p (-n).val i (j+n) k).2.symm.right (y^(-n).val)⁻¹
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

theorem deltaMean (n j : F) : avg (delta n j) = 0 := by
  have h : avg (fun k => account j (k-n*j)) = avg (account j) := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      avg_equiv (Equiv.addRight (-(n*j))) (account j)
  unfold delta
  rw [avg_mul,avg_sub,h,sub_self,mul_zero]

theorem deltaSq (n j k : F) : delta n j k ^ 2 ≤ 289080^2 := by
  have l := spread j k (k-n*j)
  have u := spread j (k-n*j) k
  apply sq_le_sq.mpr
  rw [abs_of_pos (by norm_num : (0:ℝ)<289080),abs_le]
  unfold delta
  split <;> constructor <;> linarith only [l,u]

theorem costMean (n j : F) :
    avg (fun k => sectionCost n j k ^ 2) ≤ arcX n ^ 2 + 289080^2 := by
  have h := avg_mono (f:=fun k => sectionCost n j k ^ 2)
    (g:=fun k => arcX n ^ 2 + 2*arcX n*delta n j k + (289080:ℝ)^2)
    (fun k => by unfold sectionCost; linarith only [deltaSq n j k])
  rw [avg_add,avg_add,avg_mul,deltaMean,avg_const,avg_const,mul_zero,add_zero] at h
  exact h

theorem arcMean :
    avg (fun n => (arcX n ^ 2 + 289080^2) + arcY n ^ 2) ≤ 524000000000 := by
  have a : ∑ i, arc i = 90 := by unfold arc; norm_cast
  have b : ∑ i, arc i ^ 2 = 570 := by unfold arc; norm_cast
  have eq (n : F) : (arcX n ^ 2 + 289080^2) + arcY n ^ 2 =
      (118000^2+26100^2)*arc n^2 + (2*1000*(118000+26100))*arc n +
        (2*1000^2+289080^2) := by unfold arcX arcY; ring
  rw [Crown.Grid.avg_eq]
  simp only [eq,sum_add_distrib,← mul_sum,a,b,sum_const,card_univ,
    show Fintype.card F = 19 by decide,nsmul_eq_mul]
  norm_num

#print axioms arcBounds
#print axioms costMean
#print axioms arcMean
end
end MIPStar.Connes.Phase3Obstruction
