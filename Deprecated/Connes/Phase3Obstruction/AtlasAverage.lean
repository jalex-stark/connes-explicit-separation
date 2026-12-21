import Connes.Phase3Obstruction.AtlasAverage
import Deprecated.Connes.Phase3Obstruction.AtlasTransfer

/-! Declarations formerly in `Connes.Phase3Obstruction.AtlasAverage` that no main theorem uses. -/

/-! Average the affine potential first, following OrientationCost.
Retain symbolic coefficients so different panels can be priced differently. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

open Finset Hinge
open Oriented (arcSq)
variable {μ δ : ℝ}

def xFee (a b v h o μ δ : ℝ) (n j k : F) :=
  roll a b v h o j*arc n+toll v o μ δ+delta a b v h o n j k
def yFee (b v h o μ δ : ℝ) (n : F) :=
  axis b v h o*arc n+toll v o μ δ

theorem copyBounds (p : Replica D x y a b v h o μ δ) (dx : disp x D ≤ μ) (dy : disp y D ≤ μ) (n i j k : F) :
    WeightedNear D (xFee a b v h o μ δ n j k) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (yFee b v h o μ δ n) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (xFee a b v h o μ δ n j (k+n*j)) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (yFee b v h o μ δ n) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have pos := (disp_pos _ _).trans dx
  have u := copyForward p dx dy n i j k
  have g := (copyForward p dx dy n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have f := (copyForward p dx dy n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at g
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at f
  unfold xFee yFee toll
  exact ⟨u.1.mono (by linarith only [pos]),u.2.mono (by linarith only [pos]),
    g.mono (by linarith only [pos,disp_digit dx n]),
    f.mono (by linarith only [pos,disp_digit dy n])⟩

theorem centered (n j : F) : avg (delta a b v h o n j) = 0 := by
  have t : avg (fun k => bank a b v h o j (k-n*j)) = avg (bank a b v h o j) := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      avg_equiv (Equiv.addRight (-(n*j))) (bank a b v h o j)
  unfold delta
  rw [avg_mul,avg_sub,t,sub_self,mul_zero]

theorem delta2 (n j : F) : avg (fun k => delta a b v h o n j k ^ 2) ≤ 120 * slope a b v h o j ^ 2 := by
  let f (k : F) := ((k.val:ℝ)-9)^2
  have g : avg f = 30 := by
    have a : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
    have b : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
    have e (i : F) : f i = (i.val:ℝ)^2 - 18*i.val + 81 := by unfold f; ring
    simp only [Crown.Grid.avg_eq,e,sum_add_distrib,sum_sub_distrib,← mul_sum,a,b,
      sum_const,card_univ,show Fintype.card F=19 by decide,nsmul_eq_mul]
    norm_num
  have w : avg (fun k => f (k-n*j)) = avg f := by
    apply Eq.trans _ (avg_equiv (Equiv.addRight (-(n*j))) f)
    exact avg_congr (fun k => congrArg f (sub_eq_add_neg k (n*j)))
  have m (k : F) : delta a b v h o n j k ^ 2 ≤ 2*slope a b v h o j^2 * (f k + f (k-n*j)) := by
    have t : delta a b v h o n j k ^ 2 = slope a b v h o j^2 * ((k.val:ℝ)-(k-n*j).val)^2 := by
      unfold delta bank
      split <;> ring
    rw [t,mul_comm 2 (slope a b v h o j^2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold f
    linarith only [sq_nonneg ((k.val:ℝ)+(k-n*j).val-18)]
  apply (avg_mono m).trans_eq
  rw [avg_mul,avg_add,w,g]
  ring

theorem costMean (n j : F) :
    avg (fun k => xFee a b v h o μ δ n j k ^ 2) ≤
      (roll a b v h o j*arc n+toll v o μ δ)^2 + 120*slope a b v h o j^2 := by
  let c := roll a b v h o j*arc n+toll v o μ δ
  have e (k : F) : xFee a b v h o μ δ n j k^2 =
      c^2 + 2*c*delta a b v h o n j k + delta a b v h o n j k^2 := by unfold c xFee; ring
  simp only [e,avg_add,avg_mul,avg_const,centered,mul_zero,add_zero]
  exact add_le_add le_rfl (delta2 n j)

#print axioms copyBounds
#print axioms costMean
end
end MIPStar.Connes.Phase3Obstruction.Atlas
