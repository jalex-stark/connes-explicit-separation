import Connes.Phase3Obstruction.LumenCorner

/-! Transfer the terminal projection and measured errors to
the unitary corner. Keep the marked relation on its coarser scale. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen
open Sundial (Refined)
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ}

theorem finish {m : ℕ} (lo : 21 ≤ m) (hp : 0 < hsNorm P)
    (hz : disp B.z P ≤ Weighted.budget 23 (hsNorm P))
    (hh : 24 ≤ l ∧ f*tiny r ≤ 1023/1024*(5/16*tiny m))
    (h : IsStarProjection Q) (hn : hsNorm (P-Q) ≤ Weighted.budget l (hsNorm P))
    (hE : focus B Q ≤ (f*Weighted.budget r (hsNorm P))^2)
    (hT : Passed Q (1/100*(f*Weighted.budget r (hsNorm P))) (targetTest B)) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (9/2*tiny m) (tiny 15) ∧ Refined U (tiny m) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  obtain ⟨hl,he⟩ := hh
  have hs : 1023/1024*hsNorm P ≤ hsNorm Q := by
    have t := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at t
    have y := hn.trans (budget_le (n:=10) ha (by omega))
    rw [Weighted.budget, show tiny 10 = 1/1024 by norm_num [tiny]] at y
    linarith only [t,y]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  have ht : 0 ≤ 5/16*tiny m := mul_nonneg (by norm_num) (tiny_pos m).le
  have goal := corner (r:=5/16*tiny m) (s:=tiny 21) (B:=B) h
    (by linarith only [hp,hd]) ht (by linarith only [tiny_anti lo,tiny_pos m])
  rw [show 16/5*(5/16*tiny m) = tiny m by ring,
      show 64*tiny 21 = tiny 15 by norm_num [tiny]] at goal
  have bound : f*Weighted.budget r (hsNorm P) ≤ 5/16*tiny m*hsNorm Q := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs ht)
    unfold Weighted.budget
    linarith only [mul_le_mul_of_nonneg_right he ha]
  apply goal
  · exact hE.trans (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (budget_nonneg _ ha)) bound 2)
  · apply (move_lipschitz B.z P Q).trans
    have hx := (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=23) (m:=1) ha (by norm_num) hl)
    exact ((add_le_add hz hx).trans (budget_sum (k:=22) ha (by decide) (by decide))).trans
      (change_scale (i:=21) hb hd (by decide))
  · intro i
    exact WeightedNear.mono (hT i) (by linarith only [bound])

#print axioms finish
end MIPStar.Connes.Phase3Obstruction.Lumen
