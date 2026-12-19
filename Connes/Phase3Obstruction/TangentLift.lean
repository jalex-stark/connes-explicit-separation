import Connes.Phase3Obstruction.Tangent

/-! Keep the two line errors separate. The four summands of the
panel price pay for the two squared norms with coefficient one. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open Positive (sumPair conjugation err)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 990000
set_option maxRecDepth 16000
noncomputable section
variable {d : ℕ} {X : CMatrix d}

theorem line (p q : F → Test d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    hsNorm ((-(1/2):ℝ) • avg (fun n => err X (p n) + err X (q n))) ^ 2 ≤
      avg (fun n => probe (p n) X + probe (q n) X) := by
  let m (n : F) := 4*(probe (p n) X + probe (q n) X)
  have h (n : F) : hsNorm (err X (p n) + err X (q n)) ≤ Real.sqrt (m n) := by
    apply Real.le_sqrt_of_sq_le
    apply (sumPair (conjugation (p n).1 (p n).2 hp hu) (conjugation (q n).1 (q n).2 hp hu)).trans
    change 2*(2*probe (p n) X + 2*probe (q n) X) ≤ 4*(probe (p n) X + probe (q n) X)
    exact le_of_eq (by ring)
  have hm (n) : 0 ≤ m n := mul_nonneg (by norm_num) (add_nonneg (probe_pos _ hp) (probe_pos _ hp))
  have t := pow_le_pow_left₀ (hsNorm_nonneg _) ((hs_avg _).trans ((avg_mono h).trans (mean_root hm))) 2
  rw [Real.sq_sqrt (mean_pos hm)] at t
  unfold m at t
  rw [avg_mul] at t
  rw [hs_scale,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_pow]
  linarith only [t]

theorem charges (B : Base d) (a b : Fin 5) (hp : 0 ≤ X) (hu : X ≤ 1) :
    let x := B.H a
    let y := B.H b
    let f := lift19 x y X
    let u := lift19 x y (loss x X) - (f-P f)
    let v := lift19 x y (loss y X) - (f-Q f)
    (dot3 (metric d)).dot u u + (dot3 (metric d)).dot v v ≤ panel B a b X := by
  intro x y f u v
  rw [dot3_eq,dot3_eq,eval_panel,←avg_add]
  apply avg_mono
  intro i
  rw [←avg_add]
  apply avg_mono
  intro j
  rw [←avg_add]
  apply avg_mono
  intro k
  let p (t : Fin 4) (n : F) := shiftTest B (a,b,t,n,i,j,k)
  let g := section19 x y i j k
  have e (n : F) : err X (p 0 n) + err X (p 2 n) =
      (act g (act (x^n.val) X) - f (i+n) j (k-n*j)) +
      (act g (act (x^n.val)⁻¹ X) - f (i-n) j (k+n*j)) := by
    simp only [←act_mul]
    rfl
  have e' (n : F) : err X (p 1 n) + err X (p 3 n) =
      (act g (act (y^n.val) X) - f i (j+n) k) +
      (act g (act (y^n.val)⁻¹ X) - f i (j-n) k) := by
    simp only [←act_mul]
    rfl
  have ur : u i j k = (-(1/2):ℝ) • avg (fun n => err X (p 0 n)+err X (p 2 n)) := by
    simp only [e,avg_add,avg_sub,P_shift,P_inv]
    change act g (loss x X) - (act g X - P f i j k) = _
    simp only [loss,cyclic,map_add,map_sub,act_scale,act_avg]
    module
  have vr : v i j k = (-(1/2):ℝ) • avg (fun n => err X (p 1 n)+err X (p 3 n)) := by
    simp only [e',avg_add,avg_sub,Q_shift,Q_inv]
    change act g (loss y X) - (act g X - Q f i j k) = _
    simp only [loss,cyclic,map_add,map_sub,act_scale,act_avg]
    module
  rw [metric_self,metric_self,ur,vr]
  apply (add_le_add (line (p 0) (p 2) hp hu) (line (p 1) (p 3) hp hu)).trans
  rw [←avg_add]
  apply avg_mono
  intro n
  rw [lane,LinearMap.sum_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
  change _ ≤ probe (p 0 n) X + (probe (p 1 n) X + (probe (p 2 n) X + probe (p 3 n) X))
  exact le_of_eq (by ring)

#print axioms charges
end
end MIPStar.Connes.Phase3Obstruction.Tangent
