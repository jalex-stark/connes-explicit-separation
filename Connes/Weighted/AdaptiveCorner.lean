module

public import Connes.Weighted.Advance
public import Connes.Weighted.Project
public import Connes.Weighted.Repeat

@[expose] public section
/-! The normalization loss in the variable-exponent corner. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d n m g : ℕ} {P Q : CMatrix d} {B : Base d}

theorem six_budget {a b : ℝ} (hb : 0 ≤ b) (h : 6*a ≤ 8*b) (m : ℕ) :
    6 * budget (m+9) a ≤ budget (m+6) b := by
  have hp := mul_le_mul_of_nonneg_left h (tiny_pos (m+9)).le
  rw [budget, mul_left_comm 6]
  apply hp.trans
  rw [← mul_assoc, mul_comm (tiny _), show (8:ℝ) = 2^3 by norm_num]
  exact mul_le_mul_of_nonneg_right (tiny_mul (by omega)) hb

theorem move_lipschitz (x : UnitaryMatrix d) (P Q : CMatrix d) :
    disp x Q ≤ disp x P + 2*hsNorm (P-Q) := by
  have h := triangle (act x Q) (act x P) Q
  rw [← map_sub,act_norm, hsNorm_sub_comm Q P] at h
  unfold disp
  linarith only [h,triangle (act x P) P Q]

theorem Stage.project [NeZero d]
    (h : Stage B n P Q 0 (m+9) (m+142) (m/2+65))
    (hp : 0 < hsNorm P) (hz : disp B.z P ≤ budget (m/2+100) (hsNorm P))
    (hg : g ≤ m/2+50) (hu : g ≤ m) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (tiny m) (tiny g) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  have hs : 6*hsNorm P ≤ 8*hsNorm Q := by
    have ht := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at ht
    have he := h.near.trans (budget_le (n:=2) ha (by omega))
    rw [budget, show tiny 2 = 1/4 by norm_num [tiny]] at he
    linarith only [ht,he]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  apply Weighted.project (B:=B) h.proj (by linarith only [hp,hd]) hu
  · intro i
    apply (disp_le_sqrt B.G Q i (k:=6) (by norm_num) (by norm_num)).trans
    exact (mul_le_mul_of_nonneg_left h.energy (by norm_num : (0:ℝ) ≤ 6)).trans
      (six_budget hb hs _)
  · apply (move_lipschitz B.z P Q).trans
    have he := (mul_le_mul_of_nonneg_left h.near (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=m/2+64) (m:=1) ha (by norm_num) (by omega))
    exact ((add_le_add hz he).trans (budget_sum (k:=g+7) ha (by omega) (by omega))).trans
      (change_scale hb hd (by omega))
  · intro j
    have ht := h.paid.at_start (budget_nonneg _ ha) h.proj.nonneg
      (sub_nonneg.mp h.proj.one_sub_nonneg)
    exact WeightedNear.mono (ht.target j) (change_scale hb hd (by omega))

#print axioms Stage.project
end MIPStar.Connes.Weighted
