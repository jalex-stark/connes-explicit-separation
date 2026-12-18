module

public import Connes.Accel.MeanTransfer
public import Connes.Accel.Coefficients
public import Connes.Weighted.Local

@[expose] public section
/-! The linear price of the lamp action uses the uniform measure on
each four-dimensional grid of section shifts. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Crown.Grid Weighted FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {X : CMatrix d} (B : Base d)

def lane (a b : Fin 5) (i j k n : F) : CMatrix d →ₗ[ℝ] ℝ :=
  ∑ t : Fin 4, probe (shiftTest B (a,b,t,n,i,j,k))

def panel (a b : Fin 5) : CMatrix d →ₗ[ℝ] ℝ :=
  avg fun i => avg fun j => avg fun k => avg (lane B a b i j k)

def lamp : CMatrix d →ₗ[ℝ] ℝ := ∑ a, ∑ b, panel B a b

theorem eval_mean (p : F → CMatrix d →ₗ[ℝ] ℝ) (X : CMatrix d) :
    (avg p) X = avg fun n => p n X := by
  simp only [avg,LinearMap.smul_apply,LinearMap.sum_apply]

theorem eval_panel (a b : Fin 5) (X : CMatrix d) :
    panel B a b X = avg fun i => avg fun j => avg fun k => avg fun n =>
      lane B a b i j k n X := by simp only [panel,eval_mean]

theorem eval_lamp (X : CMatrix d) : lamp B X = ∑ a, ∑ b, panel B a b X := by
  simp only [lamp,LinearMap.sum_apply]

theorem lane_pos (hp : 0 ≤ X) (a b : Fin 5) (i j k n : F) : 0 ≤ lane B a b i j k n X := by
  rw [lane,LinearMap.sum_apply]
  exact sum_nonneg fun _ _ => probe_pos _ hp

theorem panel_pos (hp : 0 ≤ X) (a b : Fin 5) : 0 ≤ panel B a b X := by
  rw [eval_panel]
  exact mean_pos fun i => mean_pos fun j => mean_pos fun k => mean_pos (lane_pos B hp a b i j k)

theorem lamp_pos (hp : 0 ≤ X) : 0 ≤ lamp B X := by
  rw [eval_lamp]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => panel_pos B hp _ _

theorem panel_le (hp : 0 ≤ X) (a b : Fin 5) : panel B a b X ≤ lamp B X := by
  rw [eval_lamp]
  exact (single_le_sum (f:=fun c => panel B a c X) (fun c _ => panel_pos B hp _ c)
    (mem_univ b)).trans (single_le_sum (f:=fun c => ∑ e, panel B c e X)
      (fun c _ => sum_nonneg fun e _ => panel_pos B hp c e) (mem_univ a))

theorem lamp_le {r : ℝ} (h : ∀ s, probe (shiftTest B s) X ≤ r) :
    lamp B X ≤ 100*r := by
  have v (a b : Fin 5) (i j k n : F) : lane B a b i j k n X ≤ 4*r := by
    rw [lane,LinearMap.sum_apply]
    exact (sum_le_sum (s:=univ) fun t _ => h (a,b,t,n,i,j,k)).trans_eq (by simp)
  have m (a b : Fin 5) : panel B a b X ≤ 4*r := by
    rw [eval_panel]
    exact avg_le fun i => avg_le fun j => avg_le fun k => avg_le (v a b i j k)
  rw [eval_lamp]
  exact (sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ)
    fun b _ => m a b).trans_eq (by simp; ring)

def allowance (a b : Fin 5) (X : CMatrix d) (i j k n : F) : ℝ := 4 * lane B a b i j k n X

theorem allowance_le (hp : 0 ≤ X) (a b : Fin 5) :
    cube (rows (allowance B a b X)) ≤ (2*Real.sqrt (lamp B X))^2 := by
  change (avg fun i => avg fun j => avg fun k => avg fun n =>
    4*lane B a b i j k n X) ≤ (2*Real.sqrt (lamp B X))^2
  simp only [avg_mul,mul_pow,Real.sq_sqrt (lamp_pos B hp)]
  rw [← eval_panel]
  linarith only [panel_le B hp a b]

theorem lane_pass (hp : 0 ≤ X) (hu : X ≤ 1)
    (a b : Fin 5) (t : Fin 4) (i j k n : F) :
    Pass X (Real.sqrt (lane B a b i j k n X)) (shiftTest B (a,b,t,n,i,j,k)) := by
  have ht := single_le_sum (f:=fun x => probe (shiftTest B (a,b,x,n,i,j,k)) X)
    (fun x _ => probe_pos _ hp) (mem_univ t)
  refine (sq_le_sq₀ (hsNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (lane_pos B hp a b i j k n),lane,LinearMap.sum_apply]
  exact (sq_le_price _ _ hp hu).trans ht

theorem mean_shift (hp : 0 ≤ X) (hu : X ≤ 1) (a b : Fin 5) :
    MeanShift (allowance B a b X) (B.H a) (B.H b) X := by
  have w (i j k n : F) : Real.sqrt (allowance B a b X i j k n) =
      2*Real.sqrt (lane B a b i j k n X) := by
    rw [allowance,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
  refine ⟨fun i j k n => mul_nonneg (by norm_num) (lane_pos B hp a b i j k n),?_,?_⟩
  · intro n i j k
    rw [w]
    exact ⟨(lane_pass B hp hu a b 0 i j k n).action hp.isSelfAdjoint,
      (lane_pass B hp hu a b 1 i j k n).action hp.isSelfAdjoint⟩
  · intro n i j k
    rw [w]
    exact ⟨(lane_pass B hp hu a b 2 i j k n).action hp.isSelfAdjoint,
      (lane_pass B hp hu a b 3 i j k n).action hp.isSelfAdjoint⟩

theorem lamp_gap [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    cost B.powers X / 200 ≤ hsNorm (X - matrixLazyMarkov B.powers X)^2 + 21500*lamp B X := by
  have h : 1 / 20 * (metric d).dot X (B.lap X) ≤
      (metric d).dot (B.lap X) (B.lap X) + 524288*(2*Real.sqrt (lamp B X))^2 :=
    five (metric d) X (fun i => loss (B.H i) X) _
      (fun i j => (mean_shift B hp hu i j).pair (allowance_le B hp i j))
      (fun i => (mean_shift B hp hu i i).diagonal (allowance_le B hp i i))
  rw [metric_self,Base.markov_powers,(metric d).scale',hs_scale,cost_dot,
    abs_of_pos (by norm_num : (0:ℝ) < 10),mul_pow,mul_pow,Real.sq_sqrt (lamp_pos B hp)] at h
  linarith only [h,lamp_pos B hp]

#print axioms lamp_gap
end
end MIPStar.Connes.Accel
