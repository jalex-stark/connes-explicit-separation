import Deprecated.Connes.Phase3Obstruction.CentralQuotas

/-!
The new prices imply the same trajectory bounds used by Caravan.
Use the initial and terminal steps from Timed and Priced.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Weighted Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 690000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {X P Q : CMatrix d}
variable {r k e q l j z f w b : ℕ} {a t : ℝ}

structure Timed (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  energy : Real.sqrt (cost B.G Q) ≤ e * budget r (hsNorm P)
  mass : Quotas B n k (q * budget r (hsNorm P)) Q
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

theorem Timed.path (h : Timed B n P Q r k e q l)
    (hn : n = 150000) (hr : r ≤ 165) (hq : 1 ≤ q) :
    Caravan B n k k (q * budget r (hsNorm P)) Q := by
  have ha := hsNorm_nonneg P
  have hu : Q ≤ 1 := sub_nonneg.mp h.proj.one_sub_nonneg
  have hs : hsNorm Q ≤ 2 * hsNorm P := by
    rw [two_mul]
    exact (hs_triangle P Q).trans (add_le_add_right (h.near.trans (budget_self _ ha)) _)
  intro i hi
  have v := (sound_block B n).pow i
  have hp := v.pos h.proj.nonneg
  have hw := v.le_one hu
  have a := h.mass.shift hi.le
  refine ⟨?_,a.ordered hp,a.after hp (by omega),hp,hw⟩
  have ht : (level (k-i):ℝ) * (q * budget r (hsNorm P)) =
      budget r (level (k-i) * (q*hsNorm P)) := by unfold Weighted.budget; ring
  have m := a.fleet hp
  rw [ht] at m ⊢
  have lt := levelPos (k-i)
  apply m.inputs hn hr (by omega) (by positivity) hp hw
  apply ((v.hs Q).trans hs).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_mul_of_one_le_left ha (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast levelOne (k-i)))

open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 760000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {D X P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ} {a s t : ℝ}

theorem Timed.shade (h : Timed B n P Q r k e q (l+1))
    (hn : n = 150000) (xs : List ℕ)
    (ht : r ≤ 165 ∧ 1 ≤ q ∧ xs.length+j = k ∧ budgetRuns k q e z xs = true ∧
       b = provisioned k xs.length e q ∧ 1000*z ≤ b ∧ 1 ≤ m ∧ m < 99 ∧
       10020*z*b ≤ massNum m*f^2 ∧ 100*q^2 ≤ m*w^2 ∧
       l+1 ≤ r ∧ 100*b ≤ 2^(r-(l+1))) :
    ∃ R, Timed B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,h₁,h₂,hf,hw,hl,hm⟩ := ht
  subst b
  have ha := hsNorm_nonneg P
  let a := budget r (hsNorm P)
  have h₀ : 0 ≤ a := budget_nonneg _ ha
  have hc : Caravan B n k xs.length (q*a) Q :=
    fun i hi => h.path hn hr hq i (by omega)
  have hx := ((sound_block B n).pow xs.length).pos h.proj.nonneg
  let b := provisioned k xs.length e q
  have hz' : 1000 * (z*a) ≤ b*a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) h₀
  obtain ⟨ha',hu,hp',hA⟩ := massEq h₁ h₂
  obtain ⟨R,hp,ho,hd,he⟩ := shadeCut _ h.proj hx
    (checkedTravel xs hv hc h₀ h.energy) hz' (caravanTravel hc h₀ h.energy) ha' hu
  refine ⟨R,hp,Real.sqrt_le_iff.mpr ⟨?_,?_⟩,?_,?_⟩
  · exact mul_nonneg (by positivity) h₀
  · have t : 10020*(z:ℝ)*b ≤ massNum m*(f:ℝ)^2 := by exact_mod_cast hf
    rw [hA] at t
    apply (mul_le_mul_iff_right₀ hp').mp
    apply he.trans
    change 501/1000 * (z*a) * (b*a) ≤ area (m/100)*(f*a)^2
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg a)]
  · have g := h.mass.shift (i:=xs.length) (by omega)
    rw [show k-xs.length=j by omega] at g
    apply Quotas.transfer g ho
      (lt_of_lt_of_le (by norm_num) ha')
    have t : 100*(q:ℝ)^2 ≤ m*(w:ℝ)^2 := by exact_mod_cast hw
    change (q*a)^2 ≤ m/100 * (w*a)^2
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg a)]
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ budget (l+1) (hsNorm P) := by
      apply hd.trans
      rw [← mul_assoc]
      have t := scalarBound ha hl hm
      push_cast at t
      exact t
    exact (add_le_add h.near step).trans_eq (budget_double _ _)

theorem endTimed {m : ℕ} (lo : 21 ≤ m) (hi : m ≤ 104) (h : Timed B n P Q r 0 e q l) (hp : 0 < hsNorm P)
    (hz : disp B.z P ≤ budget 23 (hsNorm P))
    (hh : 24 ≤ l ∧ 6*e*tiny r ≤ 1023/1024*(tiny m/24) ∧ q*tiny r ≤ tiny 111) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (tiny m) (tiny 15) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  obtain ⟨hl,he,hq⟩ := hh
  have hs : 1023/1024*hsNorm P ≤ hsNorm Q := by
    have t := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at t
    have y := h.near.trans (budget_le (n:=10) ha (by omega))
    rw [Weighted.budget, show tiny 10 = 1/1024 by norm_num [tiny]] at y
    linarith only [t,y]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  have ht : 0 ≤ tiny m/24 := div_nonneg (tiny_pos m).le (by norm_num)
  have goal := projectShort (r:=tiny m/24) (s:=tiny 21) (B:=B) h.proj
    (by linarith only [hp,hd]) ht (by linarith only [tiny_anti lo,tiny_pos m])
  rw [show 24*(tiny m/24) = tiny m by ring,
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
    have a := h.mass.fleet h.proj.nonneg
    rw [show level 0 = 1 by rfl,Nat.cast_one,one_mul] at a
    have t := a.begin (mul_nonneg (by positivity) (budget_nonneg _ ha))
      h.proj.nonneg (sub_nonneg.mp h.proj.one_sub_nonneg)
    apply WeightedNear.mono (t (.inr (.inr i)))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (by linarith only [tiny_anti hi, show 24 * tiny 110 ≤ tiny 104 by norm_num [tiny]] : tiny 110 ≤ tiny m/24) hb)
    apply le_trans _ (change_scale (i:=110) (j:=111) hb hd (by decide))
    unfold Weighted.budget
    linarith only [mul_le_mul_of_nonneg_right hq ha, mul_nonneg (tiny_pos 111).le ha]

open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 690000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {D : CMatrix d}
variable {r k e q l : ℕ}

theorem beginPriced {C : ℝ}
    (h : Accel.Raw B D (2*(71/100*tiny r))) (hd : IsSelfAdjoint D) (ha : hsNorm D = 1)
    (hc : outlay B 150000 k (D^2) ≤ C)
    (hs : 0 < 2*e*tiny r ∧ 0 < q*tiny r ∧ 2*e*tiny r ≤ tiny 23 ∧
      (10:ℝ)*(2*(7*(2*(71/100*tiny r)))) / (2*e*tiny r)^2 +
      C / (q*tiny r)^2 < 1) :
    ∃ P, Timed B (150000) P P r k e q l ∧ 0 < hsNorm P ∧
      disp B.z P ≤ budget 23 (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ j, disp (U j) D ≤ 7*(2*(71/100*tiny r)) := by
    rintro (_ | j)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG j
  obtain ⟨hx,hq,he,hu'⟩ := hs
  have hb := div_le_div_of_nonneg_right hc (sq_nonneg (q*tiny r))
  obtain ⟨X,hp,hpos,hv,hv'⟩ := jointPick (show Matrix.IsHermitian D from hd) ha U hu
    (outlay B (150000) k) (fun X => outlayPos B _ _ (X:=X)) hx hq
      (by norm_num only [Fintype.card_option,Fintype.card_fin,Nat.cast_ofNat]; exact
        (add_le_add_right hb _).trans_lt hu')
  refine ⟨X,⟨hp,?_,quotasOutlay hp.nonneg ?_,?_⟩,hpos,
    (hv none).trans (mul_le_mul_of_nonneg_right he hpos.le)⟩
  · apply (cost_sup _ _ (fun j => hv (some j))).trans_eq
    unfold Weighted.budget
    ring
  · rwa [Weighted.budget,← mul_assoc]
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

#print axioms beginPriced

end MIPStar.Connes.Phase3Obstruction.Central
