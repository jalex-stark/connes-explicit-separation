import Deprecated.Connes.Phase3Obstruction.LensCorner

/-! Apply the final projection argument of BriskShade with the
polar comparison at exponent m and a separate measured budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open Brisk
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ}

theorem finish {m : ℕ} (lo : 21 ≤ m) (h : State B n P Q r 0 e q l) (hp : 0 < hsNorm P)
    (hn : 1 ≤ q) (hz : disp B.z P ≤ budget 23 (hsNorm P))
    (hh : 24 ≤ l ∧ 6*e*tiny r ≤ 1023/1024*(tiny m/12) ∧ 300*q*tiny r ≤ 1023/1024*(tiny m/12)) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (tiny m) (tiny 15) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  obtain ⟨v,p,y⟩ := h.paid
  have energy := y.trans (mul_le_mul_of_nonneg_left
    (p.bound h.proj.nonneg hn (budget_nonneg _ ha)) (Nat.cast_nonneg (α:=ℝ) e))
  obtain ⟨hl,he,hq⟩ := hh
  have hs : 1023/1024*hsNorm P ≤ hsNorm Q := by
    have t := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at t
    have y := h.near.trans (budget_le (n:=10) ha (by omega))
    rw [Weighted.budget, show tiny 10 = 1/1024 by norm_num [tiny]] at y
    linarith only [t,y]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  have ht : 0 ≤ tiny m/12 := div_nonneg (tiny_pos m).le (by norm_num)
  have goal := corner (r:=tiny m/12) (s:=tiny 21) (B:=B) h.proj
    (by linarith only [hp,hd]) ht (by linarith only [tiny_anti lo,tiny_pos m])
  rw [show 12*(tiny m/12) = tiny m by ring,
      show 64*tiny 21 = tiny 15 by norm_num [tiny]] at goal
  apply goal
  · apply (mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ) ≤ 6)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hs ht)
    unfold Weighted.budget
    linarith only [mul_le_mul_of_nonneg_right he ha]
  · apply (move_lipschitz B.z P Q).trans
    have hx := (mul_le_mul_of_nonneg_left h.near (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=23) (m:=1) ha (by norm_num) hl)
    exact ((add_le_add hz hx).trans (budget_sum (k:=22) ha (by decide) (by decide))).trans
      (change_scale (i:=21) hb hd (by decide))
  · intro i
    have a : first B n Q ≤ (q*budget r (hsNorm P))^2 := by
      have b := p.cap
      rw [reserve,Nat.cast_zero,zero_mul,add_zero] at b
      linarith only [b,sq_nonneg (q*v)]
    have t := (Credit.readChecks h.proj.nonneg (sub_nonneg.mp h.proj.one_sub_nonneg)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg (by positivity) (budget_nonneg _ ha))) (readFirst h.proj.nonneg a).2.2).2
    apply WeightedNear.mono (t (.inr (.inr i)))
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (show 0 ≤ tiny m/12/100 by positivity))
    unfold Weighted.budget
    linarith only [mul_le_mul_of_nonneg_right hq ha]

#print axioms finish
end MIPStar.Connes.Phase3Obstruction.Lens
