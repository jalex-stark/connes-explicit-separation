import Connes.Phase3Obstruction.OrientedLines

/-! The squared residual uses both orientations. A translation in the
central coordinate ensures their squared means agree. -/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Central (Linked linked_cube linked_avg)
open Accel (mean_root mean_pos)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {c : F → F → F → ℝ} {t : F → F → ℝ}

def pairPrice (c : F → F → F → ℝ) (j k : F) :=
  1/2 * (avg (fun n => c j k n^2) + avg (fun n => c j (k+n*j) n ^ 2))

theorem pairMeanEq (c : F → F → F → ℝ) : (avg fun j => avg (pairPrice c j)) = all c := by
  apply avg_congr
  intro j
  have t (n : F) : avg (fun k => c j (k+n*j) n ^ 2) = avg (fun k => c j k n^2) :=
    avg_equiv (Equiv.addRight (n*j)) (fun z => c j z n^2)
  unfold pairPrice
  rw [avg_mul,avg_add,avg_comm (fun k n => c j (k+n*j) n ^ 2),
    avg_comm (fun k n => c j k n ^ 2)]
  simp only [t]
  ring

variable (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1)
include p hx

theorem xSq (i j k : F) :
    hsNorm (lift19 a b (cyclic x X) i j k - P (lift19 a b X) i j k)^2 ≤
      δ^2*pairPrice c j k := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg,pairPrice,
    mul_left_comm, mul_add]
  apply halfSquare
  · rw [←P_shift]
    apply squareMean
    intro n
    rw [←act_mul, lift19]
    exact ((p i j k n).1.action hx).trans_eq (by ring)
  · rw [←P_inv]
    apply squareMean
    intro n
    rw [←act_mul,lift19]
    have m := (p (i-n) j (k+n*j) n).1.symm.right (x^n.val)⁻¹
    rw [sub_add_cancel,add_sub_cancel_right,mul_inv_cancel_right] at m
    exact (m.action hx).trans_eq (by ring)

theorem ySq (i j k : F) :
    hsNorm (lift19 a b (cyclic y X) i j k - Q (lift19 a b X) i j k)^2 ≤
      δ^2*avg (fun n => t k n ^ 2) := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  set M := δ^2*avg (fun n => t k n ^ 2)
  apply le_trans _ (show 1/2*(M+M) ≤ M by linarith)
  apply halfSquare
  · rw [←Q_shift]
    apply squareMean
    intro n
    rw [←act_mul, lift19]
    exact ((p i j k n).2.action hx).trans_eq (by ring)
  · rw [←Q_inv]
    apply squareMean
    intro n
    rw [←act_mul, lift19]
    have m := (p i (j-n) k n).2.symm.right (y^n.val)⁻¹
    rw [sub_add_cancel,mul_inv_cancel_right] at m
    exact (m.action hx).trans_eq (by ring)

theorem bothSq (i j k : F) :
    let f := lift19 a b X
    let R := f - P f + (f - Q f)
    hsNorm (lift19 a b (loss x X + loss y X) i j k - R i j k)^2 ≤
      4/3*δ^2*pairPrice c j k + 4*δ^2*avg (fun n => t k n^2) := by
  let A := lift19 a b (cyclic x X) i j k - P (lift19 a b X) i j k
  let B := lift19 a b (cyclic y X) i j k - Q (lift19 a b X) i j k
  intro f R
  have h : lift19 a b (loss x X + loss y X) i j k - R i j k = -(A+B) := by
    simp only [A,B,R,f,Pi.add_apply,Pi.sub_apply,lift19,loss,map_add,map_sub]
    abel
  rw [h,hsNorm_neg]
  linarith only [xSq p hx i j k,ySq p hx i j k,sq_nonneg (hsNorm A-3*hsNorm B),
    pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_add_le A B) 2]

#print axioms bothSq
end
end MIPStar.Connes.Phase3Obstruction.Oriented
