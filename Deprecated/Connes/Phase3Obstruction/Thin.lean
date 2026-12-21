import Connes.Phase3Obstruction.Thin
import Deprecated.Connes.Phase3Obstruction.Panel

/-! Declarations formerly in `Connes.Phase3Obstruction.Thin` that no main theorem uses. -/

/-!
A smaller positive charge for the five lamp averages. Keep the separate
errors through the last summation, instead of replacing each panel by
the entire lamp cost. The 10 off-diagonal and 5 diagonal terms below
are the ones used by FiveSharp/Five.lean. The local estimates are from
Accel/LampMean.lean and Accel/MeanTransfer.lean.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
noncomputable section

variable {d : ℕ} {X : CMatrix d} (B : Base d)

theorem lampEval (X : CMatrix d) : lampPrice B X =
    1/256 * off (fun i j => panel B i j X) + 3/512 * diag (fun i j => panel B i j X) := by
  simp only [lampPrice,off,diag,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem lampCheap {r : ℝ} (h : ∀ s, probe (shiftTest B s) X ≤ r) :
    lampPrice B X ≤ 35/128*r := by
  have v (a b : Fin 5) (i j k n : F) : lane B a b i j k n X ≤ 4*r := by
    rw [lane,LinearMap.sum_apply]
    exact (sum_le_sum (s:=univ) fun t _ => h (a,b,t,n,i,j,k)).trans_eq (by simp)
  have m (a b : Fin 5) : panel B a b X ≤ 4*r := by
    rw [eval_panel]
    exact avg_le fun i => avg_le fun j => avg_le fun k => avg_le (v a b i j k)
  rw [lampEval,off,diag]
  linarith only [m 0 0,m 1 1,m 2 2,m 3 3,m 4 4,m 0 1,m 0 2,m 0 3,m 0 4,
    m 1 2,m 1 3,m 1 4,m 2 3,m 2 4,m 3 4]

theorem lampPositive (hp : 0 ≤ X) : 0 ≤ lampPrice B X := by
  rw [lampEval]
  exact add_nonneg (mul_nonneg (by norm_num) (offPos _ (panel_pos B hp)))
    (mul_nonneg (by norm_num) (diagPos _ (panel_pos B hp)))

theorem lampLocal [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    Accel.Gap B.powers (512 * Real.sqrt (lampPrice B X)) X := by
  let v (a b : Fin 5) := panel B a b X
  have pv (a b : Fin 5) : 0 ≤ v a b := panel_pos B hp a b
  have k (a b : Fin 5) :
      Accel.cube (rows (allowance B a b X)) ≤ (Real.sqrt (4*v a b))^2 := by
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (pv a b))]
    change (avg fun i => avg fun j => avg fun k => avg fun n =>
      4*lane B a b i j k n X) ≤ _
    simp only [avg_mul]
    exact (congrArg (fun x : ℝ => 4*x) (eval_panel B a b X).symm).le
  have h : 1/20 * (metric d).dot X (B.lap X) ≤ (metric d).dot (B.lap X) (B.lap X) +
      100 * (1024 * off v + 1536 * diag v) := by
    apply sumPanel (metric d) X (fun i => loss (B.H i) X) v pv
    · intro i j
      have t := (mean_shift B hp hu i j).pair (k i j)
      rwa [Real.sq_sqrt (mul_nonneg (by norm_num) (pv i j))] at t
    · intro i
      have t := (mean_shift B hp hu i i).diagonal (k i i)
      rwa [Real.sq_sqrt (mul_nonneg (by norm_num) (pv i i))] at t
  rw [metric_self,Base.markov_powers,(metric d).scale', hs_scale, cost_dot,
    abs_of_pos (by norm_num : (0:ℝ) < 10)] at h
  rw [Accel.Gap,mul_pow,Real.sq_sqrt (lampPositive B hp),lampEval]
  dsimp [v] at h
  linarith only [h]

#print axioms lampLocal
#print axioms lampCheap
end
end MIPStar.Connes.Phase3Obstruction
