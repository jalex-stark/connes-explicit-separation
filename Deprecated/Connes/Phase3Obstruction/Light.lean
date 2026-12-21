import Deprecated.Connes.Phase3Obstruction.Pump
import Deprecated.Connes.Phase3Obstruction.Cost
import Deprecated.Connes.Phase3Obstruction.Window
import Deprecated.Connes.Phase3Obstruction.Transport

/-! The integer schedule using split path charges. The scalar estimates,
coarea argument and terminal conversion are unchanged. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted FiveSharp Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {D P Q : CMatrix d}
variable {r k e q l j z f w b : ℕ}

structure Light (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  energy : Real.sqrt (cost B.G Q) ≤ e * budget r (hsNorm P)
  mass : Funds B n k (q * budget r (hsNorm P)) Q
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

theorem Light.run (h : Light B n P Q r k e q l)
    (hn : n = 2^18) (hr : r ≤ 214) (hq : 1 ≤ q) :
    Run B n k (q * budget r (hsNorm P)) Q := by
  have ha := hsNorm_nonneg P
  have hu : Q ≤ 1 := sub_nonneg.mp h.proj.one_sub_nonneg
  have hs : hsNorm Q ≤ 2 * hsNorm P := by
    rw [two_mul]
    exact (hs_triangle P Q).trans (add_le_add_right (h.near.trans (budget_self _ ha)) _)
  have hm := h.mass
  have ht : (q:ℝ) * budget r (hsNorm P) = budget r (q*hsNorm P) := mul_left_comm _ _ _
  rw [ht] at hm ⊢
  exact hm.run hn hr (by positivity) h.proj.nonneg hu
    (hs.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ha (by exact_mod_cast hq)) (by norm_num)))

theorem Light.advanceFine (h : Light B n P Q r k e q (l+1))
    (hn : n = 2^18) (xs : List ℕ)
    (ht : r ≤ 214 ∧ 1 ≤ q ∧ xs.length+j ≤ k ∧ valid q e z xs = true ∧
       b = travel xs.length e q ∧ 1000*z ≤ b ∧ 5*z*b ≤ f^2 ∧ 3*q^2 ≤ w^2 ∧
       l+1 ≤ r ∧ 3*b ≤ 2^(r-(l+1))) :
    ∃ R, Light B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,hf,hw,hl,hm⟩ := ht
  subst b
  have ha := hsNorm_nonneg P
  let a := budget r (hsNorm P)
  have h₀ : 0 ≤ a := budget_nonneg _ ha
  have hc : Run B n xs.length (q*a) Q :=
    fun i hi => h.run hn hr hq i (by omega)
  have hx := ((sound_block B n).pow xs.length).pos h.proj.nonneg
  let b := travel xs.length e q
  have hz' : 1000 * (z*a) ≤ b*a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) h₀
  obtain ⟨R,hp,ho,hd,he⟩ := cutNarrow _ h.proj hx
    (chain xs hv hc h₀ h.energy) hz' (journey hc h.energy)
  refine ⟨R,hp,Real.sqrt_le_iff.mpr ⟨?_,he.trans ?_⟩,?_,?_⟩
  · exact mul_nonneg (by positivity) h₀
  · have m : 5*(z:ℝ)*b ≤ (f:ℝ)^2 := by exact_mod_cast hf
    change 5 * (z*a) * (b*a) ≤ (f*a)^2
    convert mul_le_mul_of_nonneg_right m (sq_nonneg a) using 1 <;> ring
  · apply Funds.recut (h.mass.shift (i:=xs.length) (l:=j) hk) ho
    have m : 3*(q:ℝ)^2 ≤ (w:ℝ)^2 := by exact_mod_cast hw
    rw [mul_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right m (sq_nonneg _)
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ budget (l+1) (hsNorm P) := by
      apply hd.trans
      rw [← mul_assoc]
      have m := scalarBound ha hl hm
      push_cast at m
      exact m
    exact (add_le_add h.near step).trans_eq (budget_double _ _)

theorem beginLight
    (h : Accel.Raw B D (2*tiny r)) (hd : IsSelfAdjoint D) (ha : hsNorm D = 1)
    (hs : 0 < 2*e*tiny r ∧ 0 < q*tiny r ∧ 2*e*tiny r ≤ tiny 23 ∧
      (10:ℝ)*(2*(7*(2*tiny r))) / (2*e*tiny r)^2 +
      fair (2^18) k * (tiny r)^2 / (q*tiny r)^2 < 1) :
    ∃ P, Light B (2^18) P P r k e q l ∧ 0 < hsNorm P ∧
      disp B.z P ≤ budget 23 (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ j, disp (U j) D ≤ 7*(2*tiny r) := by
    rintro (_ | j)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG j
  obtain ⟨hx,hq,he,hu'⟩ := hs
  have hb := div_le_div_of_nonneg_right (fairBill h hd (2^18) k) (sq_nonneg (q*tiny r))
  obtain ⟨X,hp,hpos,hv,hv'⟩ := jointPick (show Matrix.IsHermitian D from hd) ha U hu
    (gross B (2^18) k) (fun X => grossPositive B _ _ (X:=X)) hx hq
      (by norm_num only [Fintype.card_option,Fintype.card_fin,Nat.cast_ofNat]; exact
        (add_le_add_right hb _).trans_lt hu')
  refine ⟨X,⟨hp,?_,fundsOfGross hp.nonneg ?_,?_⟩,hpos,
    (hv none).trans (mul_le_mul_of_nonneg_right he hpos.le)⟩
  · apply (cost_sup _ _ (fun j => hv (some j))).trans_eq
    unfold Weighted.budget
    ring
  · rwa [Weighted.budget,← mul_assoc]
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

theorem endLight {m : ℕ} (lo : 21 ≤ m) (hi : m ≤ 104) (h : Light B n P Q r 0 e q l) (hp : 0 < hsNorm P)
    (hz : disp B.z P ≤ budget 23 (hsNorm P))
    (hh : 24 ≤ l ∧ 6*e*tiny r ≤ 31/32*(tiny m/33) ∧ 8*q*tiny r ≤ tiny 111) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (tiny m) (tiny 15) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  obtain ⟨hl,he,hq⟩ := hh
  have hs : 31/32*hsNorm P ≤ hsNorm Q := by
    have t := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at t
    have y := h.near.trans (budget_le (n:=5) ha (by omega))
    rw [Weighted.budget, show tiny 5 = 1/32 by norm_num [tiny]] at y
    linarith only [t,y]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  have ht : 0 ≤ tiny m/33 := div_nonneg (tiny_pos m).le (by norm_num)
  have goal := projectFine (r:=tiny m/33) (s:=tiny 21) (B:=B) h.proj
    (by linarith only [hp,hd]) ht (by linarith only [tiny_anti lo,tiny_pos m])
  rw [show 33*(tiny m/33) = tiny m by ring,
      show 64*tiny 21 = tiny 15 by norm_num [tiny]] at goal
  apply goal
  · apply (mul_le_mul_of_nonneg_left h.energy (by norm_num : (0:ℝ) ≤ 6)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hs ht)
    unfold Weighted.budget
    linarith only [mul_le_mul_of_nonneg_right he ha]
  · apply (move_lipschitz B.z P Q).trans
    have hx := (mul_le_mul_of_nonneg_left h.near (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=23) (m:=1) ha (by norm_num) hl)
    exact ((add_le_add hz hx).trans (budget_sum (k:=22) ha (by decide) (by decide))).trans
      (change_scale (i:=21) hb hd (by decide))
  · intro i
    have t := h.mass.begin (mul_nonneg (by positivity) (budget_nonneg _ ha))
      h.proj.nonneg (sub_nonneg.mp h.proj.one_sub_nonneg)
    apply WeightedNear.mono (t (.inr (.inr i)))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (by linarith only [tiny_anti hi, show 33 * tiny 110 ≤ tiny 104 by norm_num [tiny]] : tiny 110 ≤ tiny m/33) hb)
    apply le_trans _ (change_scale (i:=110) (j:=111) hb hd (by decide))
    unfold Weighted.budget
    linarith only [mul_le_mul_of_nonneg_right hq ha]

#print axioms beginLight
#print axioms Light.advanceFine
#print axioms endLight
end MIPStar.Connes.Phase3Obstruction
