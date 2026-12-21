import Deprecated.Connes.Phase3Obstruction.Light
import Deprecated.Connes.Phase3Obstruction.Axes

/-! The sharper recurrence on the same split account. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {X P Q : CMatrix d}
variable {r k e q l j z f w b : ℕ} {a t : ℝ}

structure Pulse (B : Base d) (n : ℕ) (t : ℝ) (X : CMatrix d) : Prop where
  pos : 0 ≤ t
  gain : cost B.G (Weighted.block B n X) ≤
    2850000*Real.sqrt (cost B.G X)*t + 2^29*t^2
  reach : hsNorm (X - Weighted.block B n X) ≤ 130*Real.sqrt (cost B.G X) + 100000*t

def Route (B : Base d) (n k : ℕ) (t : ℝ) (X : CMatrix d) : Prop :=
  ∀ i < k, Pulse B n t ((Weighted.block B n ^ i) X)

theorem Light.route (h : Light B n P Q r k e q l)
    (hn : n = 2^18) (hr : r ≤ 214) (hq : 1 ≤ q) :
    Route B n k (q * budget r (hsNorm P)) Q := by
  intro i hi
  have c := h.run hn hr hq i hi
  have b := (sound_block B n).pow i
  have hp := b.pos h.proj.nonneg
  have hu := b.le_one (sub_nonneg.mp h.proj.one_sub_nonneg)
  have a := (h.mass.shift (i:=i) (l:=0) (by omega)).begin c.pos hp hu
  have s : Passed ((Weighted.block B n ^ i) Q) (8*(q * budget r (hsNorm P))) (targetTest B) :=
    fun j => a (.inr (.inr j))
  exact ⟨c.pos,axisGain c s hp.isSelfAdjoint,localMove c s hp.isSelfAdjoint⟩

theorem Pulse.reduce (h : Pulse B n t X) :
    Real.sqrt (cost B.G (Weighted.block B n X)) ≤ Real.sqrt (cost B.G X)/64 + 2^26*t := by
  have p := h.pos
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by
    linarith only [h.gain,sq_nonneg (Real.sqrt (cost B.G X)/64 - 2^25*t),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) p,sq_nonneg t]⟩

theorem Route.travel (h : Route B n k t X) :
    hsNorm (X - (Weighted.block B n ^ k) X) +
      133*Real.sqrt (cost B.G ((Weighted.block B n ^ k) X)) ≤
      133*Real.sqrt (cost B.G X) + k*((100000+133*2^26)*t) := by
  induction k with
  | zero =>
    rw [pow_zero,Module.End.one_apply,sub_self,hsNorm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero]
  | succ k ih =>
    have y := ih fun i hi => h i (by omega)
    have c := h k (by omega)
    rw [pow_succ',Module.End.mul_apply,Nat.cast_succ]
    linarith only [c.reach,c.reduce,y,Real.sqrt_nonneg (cost B.G ((Weighted.block B n ^ k) X)),
      triangle X ((Weighted.block B n ^ k) X) (Weighted.block B n ((Weighted.block B n ^ k) X))]

def passes (q e z : ℕ) : List ℕ → Bool
  | [] => e == z
  | x::xs => decide (2850000*e*q + 2^29*q^2 ≤ x^2) && passes q x z xs

theorem rescale {w : ℕ} (h : 2850000*e*q + 2^29*q^2 ≤ w^2) (ha : 0 ≤ a) :
    2850000*(e*a)*(q*a) + 2^29*(q*a)^2 ≤ (w*a)^2 := by
  have m : (2850000:ℝ)*e*q + 2^29*(q:ℝ)^2 ≤ (w:ℝ)^2 := by exact_mod_cast h
  convert mul_le_mul_of_nonneg_right m (sq_nonneg a) using 1 <;> ring

theorem trail (xs : List ℕ) (h : passes q e z xs = true)
    (hc : Route B n xs.length (q*a) X) (ha : 0 ≤ a)
    (he : Real.sqrt (cost B.G X) ≤ e*a) :
    Real.sqrt (cost B.G ((Weighted.block B n ^ xs.length) X)) ≤ z*a := by
  induction xs generalizing X e with
  | nil =>
    simp only [passes, beq_iff_eq] at h
    simpa only [List.length_nil,pow_zero,Module.End.one_apply,h] using he
  | cons w xs ih =>
    rw [passes,Bool.and_eq_true,decide_eq_true_eq] at h
    have step := (hc 0 (Nat.succ_pos _)).gain
    rw [pow_zero,Module.End.one_apply] at step
    rw [List.length_cons,pow_succ,Module.End.mul_apply]
    apply ih h.2 _ _
    · intro i hi
      have hh := hc (i+1) (Nat.succ_lt_succ hi)
      rwa [pow_succ,Module.End.mul_apply] at hh
    · apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, step.trans ((add_le_add_left ?_ _).trans (rescale h.1 ha))⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)

/-- Accumulated motion bound with the terminal (nonnegative) energy discarded. -/
def allowance (k e q : ℕ) := 133*e + k*((100000+133*2^26)*q)

theorem routeJourney {k : ℕ} (hc : Route B n k (q*a) X)
    (he : Real.sqrt (cost B.G X) ≤ e*a) :
    hsNorm (X - (Weighted.block B n ^ k) X) ≤ allowance k e q * a := by
  apply le_trans (le_add_of_nonneg_right (by positivity) |>.trans hc.travel)
  unfold allowance
  push_cast
  linarith only [he]

theorem Light.advanceFast (h : Light B n P Q r k e q (l+1))
    (hn : n = 2^18) (xs : List ℕ)
    (ht : r ≤ 214 ∧ 1 ≤ q ∧ xs.length+j ≤ k ∧ passes q e z xs = true ∧
       b = allowance xs.length e q ∧ 1000*z ≤ b ∧ 5*z*b ≤ f^2 ∧ 3*q^2 ≤ w^2 ∧
       l+1 ≤ r ∧ 3*b ≤ 2^(r-(l+1))) :
    ∃ R, Light B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,hf,hw,hl,hm⟩ := ht
  subst b
  have ha := hsNorm_nonneg P
  let a := budget r (hsNorm P)
  have h₀ : 0 ≤ a := budget_nonneg _ ha
  have hc : Route B n xs.length (q*a) Q :=
    fun i hi => h.route hn hr hq i (by omega)
  have hx := ((sound_block B n).pow xs.length).pos h.proj.nonneg
  let b := allowance xs.length e q
  have hz' : 1000 * (z*a) ≤ b*a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) h₀
  obtain ⟨R,hp,ho,hd,he⟩ := cutNarrow _ h.proj hx
    (trail xs hv hc h₀ h.energy) hz' (routeJourney hc h.energy)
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

#print axioms Light.advanceFast
end MIPStar.Connes.Phase3Obstruction
