import Connes.Phase3Obstruction.ModelTransfer

/-! The change of representatives is already paid at each end.
As in Arcs, average the square over k before averaging over n. -/
namespace MIPStar.Connes.Phase3Obstruction.Model
open AltPort Crown Crown.Grid FiveSharp Weighted Finset
open Skew (account spread)
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {x y : UnitaryMatrix d}

def copyX (n : F) : ℝ := 21450 * arc n + 15700
def copyY (n : F) : ℝ := 4590 * arc n + 15700
def copyCost (n j k : F) : ℝ := copyX n + delta n j k

theorem copyBounds (p : Replica D ε x y) (dx : disp x D ≤ 7*ε) (dy : disp y D ≤ 7*ε) (n i j k : F) :
    WeightedNear D (copyCost n j k*ε) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (copyY n*ε) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (copyCost n j (k+n*j)*ε) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (copyY n*ε) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have pos : 0 ≤ ε := by linarith only [dx,disp_pos x D]
  have u := copyForward p dx dy n i j k
  have a := (copyForward p dx dy n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (copyForward p dx dy n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  unfold copyCost copyX copyY
  exact ⟨u.1.mono (by linarith only [pos]),u.2.mono (by linarith only [pos]),
    a.mono (by linarith only [pos,disp_digit dx n]),
    b.mono (by linarith only [pos,disp_digit dy n])⟩

theorem deltaMean (n j : F) : avg (delta n j) = 0 := by
  have h : avg (fun k => account j (k-n*j)) = avg (account j) := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      avg_equiv (Equiv.addRight (-(n*j))) (account j)
  unfold delta
  rw [avg_mul,avg_sub,h,sub_self,mul_zero]

theorem deltaSq (n j k : F) : delta n j k ^ 2 ≤ 50292^2 := by
  have l := spread j k (k-n*j)
  have u := spread j (k-n*j) k
  apply sq_le_sq.mpr
  rw [abs_of_pos (by norm_num : (0:ℝ)<50292),abs_le]
  unfold delta
  split <;> constructor <;> linarith only [l,u]

theorem costMean (n j : F) :
    avg (fun k => copyCost n j k ^ 2) ≤ copyX n ^ 2 + 50292^2 := by
  have h := avg_mono (f:=fun k => copyCost n j k ^ 2)
    (g:=fun k => copyX n ^ 2 + 2*copyX n*delta n j k + (50292:ℝ)^2)
    (fun k => by unfold copyCost; linarith only [deltaSq n j k])
  rw [avg_add,avg_add,avg_mul,deltaMean,avg_const,avg_const,mul_zero,add_zero] at h
  exact h

theorem arcMean :
    avg (fun n => (copyX n ^ 2 + 50292^2) + copyY n ^ 2) ≤ 21400000000 := by
  have a : ∑ i, arc i = 90 := by unfold arc; norm_cast
  have b : ∑ i, arc i ^ 2 = 570 := by unfold arc; norm_cast
  have eq (n : F) : (copyX n ^ 2 + 50292^2) + copyY n ^ 2 =
      (21450^2+4590^2)*arc n^2 + (2*15700*(21450+4590))*arc n +
        (2*15700^2+50292^2) := by unfold copyX copyY; ring
  rw [Crown.Grid.avg_eq]
  simp only [eq,sum_add_distrib,← mul_sum,a,b,sum_const,card_univ,
    show Fintype.card F = 19 by decide,nsmul_eq_mul]
  norm_num

#print axioms copyBounds
#print axioms costMean
#print axioms arcMean
end
end MIPStar.Connes.Phase3Obstruction.Model
