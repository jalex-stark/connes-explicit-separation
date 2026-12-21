import Deprecated.Connes.Phase3Obstruction.Forecast
import Deprecated.Connes.Phase3Obstruction.FleetRate
import Deprecated.Connes.Phase3Obstruction.Light

/-! The revised integer schedule with individually priced paths. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {X P Q : CMatrix d}
variable {r k e q l j z f w b : ℕ} {a t : ℝ}

structure Rally (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  energy : Real.sqrt (cost B.G Q) ≤ e * budget r (hsNorm P)
  mass : Fleet B n k (q * budget r (hsNorm P)) Q
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

structure Voyage (B : Base d) (n : ℕ) (t : ℝ) (X : CMatrix d) : Prop where
  pos : 0 ≤ t
  gain : cost B.G (Weighted.block B n X) ≤
    1730000*Real.sqrt (cost B.G X)*t + 2^32*t^2
  reach : hsNorm (X - Weighted.block B n X) ≤ 121*Real.sqrt (cost B.G X) + 103000*t

def Course (B : Base d) (n k : ℕ) (t : ℝ) (X : CMatrix d) : Prop :=
  ∀ i < k, Voyage B n t ((Weighted.block B n ^ i) X)

theorem Rally.route (h : Rally B n P Q r k e q l)
    (hn : n = 150000) (hr : r ≤ 165) (hq : 1 ≤ q) :
    Course B n k (q * budget r (hsNorm P)) Q := by
  have ha := hsNorm_nonneg P
  have hu : Q ≤ 1 := sub_nonneg.mp h.proj.one_sub_nonneg
  have hs : hsNorm Q ≤ 2 * hsNorm P := by
    rw [two_mul]
    exact (hs_triangle P Q).trans (add_le_add_right (h.near.trans (budget_self _ ha)) _)
  have hm := h.mass
  have ht : (q:ℝ) * budget r (hsNorm P) = budget r (q*hsNorm P) := mul_left_comm _ _ _
  rw [ht] at hm ⊢
  have hb : hsNorm Q ≤ 2*(q*hsNorm P) := hs.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left ha (by exact_mod_cast hq)) (by norm_num))
  intro i hi
  have b := (sound_block B n).pow i
  have c := (hm.shift (i:=i) (l:=1) (by omega)).inputs hn hr le_rfl (by positivity)
    (b.pos h.proj.nonneg) (b.le_one hu) ((b.hs Q).trans hb)
  exact ⟨c.pos,c.gain,c.movement⟩

theorem Voyage.reduce (h : Voyage B n t X) :
    Real.sqrt (cost B.G (Weighted.block B n X)) ≤ Real.sqrt (cost B.G X)/64 + 2^26*t := by
  have p := h.pos
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by
    linarith only [h.gain,sq_nonneg (Real.sqrt (cost B.G X)/64 - 2^25*t),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) p,sq_nonneg t]⟩

theorem Course.travel (h : Course B n k t X) :
    hsNorm (X - (Weighted.block B n ^ k) X) +
      123*Real.sqrt (cost B.G ((Weighted.block B n ^ k) X)) ≤
      123*Real.sqrt (cost B.G X) + k*((103000+123*2^26)*t) := by
  induction k with
  | zero =>
    rw [pow_zero,Module.End.one_apply,sub_self,hsNorm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero]
  | succ k ih =>
    have y := ih fun i hi => h i (by omega)
    have c := h k (by omega)
    rw [pow_succ',Module.End.mul_apply,Nat.cast_succ]
    linarith only [c.reach,c.reduce,y,Real.sqrt_nonneg (cost B.G ((Weighted.block B n ^ k) X)),
      triangle X ((Weighted.block B n ^ k) X) (Weighted.block B n ((Weighted.block B n ^ k) X))]

def runs (q e z : ℕ) : List ℕ → Bool
  | [] => e == z
  | x::xs => decide (1730000*e*q + 2^32*q^2 ≤ x^2) && runs q x z xs

theorem adjust {w : ℕ} (h : 1730000*e*q + 2^32*q^2 ≤ w^2) (ha : 0 ≤ a) :
    1730000*(e*a)*(q*a) + 2^32*(q*a)^2 ≤ (w*a)^2 := by
  have m : (1730000:ℝ)*e*q + 2^32*(q:ℝ)^2 ≤ (w:ℝ)^2 := by exact_mod_cast h
  convert mul_le_mul_of_nonneg_right m (sq_nonneg a) using 1 <;> ring

theorem trackSteps (xs : List ℕ) (h : runs q e z xs = true)
    (hc : Course B n xs.length (q*a) X) (ha : 0 ≤ a)
    (he : Real.sqrt (cost B.G X) ≤ e*a) :
    Real.sqrt (cost B.G ((Weighted.block B n ^ xs.length) X)) ≤ z*a := by
  induction xs generalizing X e with
  | nil =>
    simp only [runs, beq_iff_eq] at h
    simpa only [List.length_nil,pow_zero,Module.End.one_apply,h] using he
  | cons w xs ih =>
    rw [runs,Bool.and_eq_true,decide_eq_true_eq] at h
    have step := (hc 0 (Nat.succ_pos _)).gain
    rw [pow_zero,Module.End.one_apply] at step
    rw [List.length_cons,pow_succ,Module.End.mul_apply]
    apply ih h.2 _ _
    · intro i hi
      have hh := hc (i+1) (Nat.succ_lt_succ hi)
      rwa [pow_succ,Module.End.mul_apply] at hh
    · apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, step.trans ((add_le_add_left ?_ _).trans (adjust h.1 ha))⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)

/-- Accumulated motion bound with the terminal (nonnegative) energy discarded. -/
def provision (k e q : ℕ) := 123*e + k*((103000+123*2^26)*q)

theorem courseTravel {k : ℕ} (hc : Course B n k (q*a) X)
    (he : Real.sqrt (cost B.G X) ≤ e*a) :
    hsNorm (X - (Weighted.block B n ^ k) X) ≤ provision k e q * a := by
  apply le_trans (le_add_of_nonneg_right (by positivity) |>.trans hc.travel)
  unfold provision
  push_cast
  linarith only [he]

theorem Rally.advance (h : Rally B n P Q r k e q (l+1))
    (hn : n = 150000) (xs : List ℕ)
    (ht : r ≤ 165 ∧ 1 ≤ q ∧ xs.length+j ≤ k ∧ runs q e z xs = true ∧
       b = provision xs.length e q ∧ 1000*z ≤ b ∧ 5*z*b ≤ f^2 ∧ 3*q^2 ≤ w^2 ∧
       l+1 ≤ r ∧ 3*b ≤ 2^(r-(l+1))) :
    ∃ R, Rally B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,hf,hw,hl,hm⟩ := ht
  subst b
  have ha := hsNorm_nonneg P
  let a := budget r (hsNorm P)
  have h₀ : 0 ≤ a := budget_nonneg _ ha
  have hc : Course B n xs.length (q*a) Q :=
    fun i hi => h.route hn hr hq i (by omega)
  have hx := ((sound_block B n).pow xs.length).pos h.proj.nonneg
  let b := provision xs.length e q
  have hz' : 1000 * (z*a) ≤ b*a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) h₀
  obtain ⟨R,hp,ho,hd,he⟩ := cutNarrow _ h.proj hx
    (trackSteps xs hv hc h₀ h.energy) hz' (courseTravel hc h.energy)
  refine ⟨R,hp,Real.sqrt_le_iff.mpr ⟨?_,he.trans ?_⟩,?_,?_⟩
  · exact mul_nonneg (by positivity) h₀
  · have m : 5*(z:ℝ)*b ≤ (f:ℝ)^2 := by exact_mod_cast hf
    change 5 * (z*a) * (b*a) ≤ (f*a)^2
    convert mul_le_mul_of_nonneg_right m (sq_nonneg a) using 1 <;> ring
  · apply Fleet.recut (h.mass.shift (i:=xs.length) (l:=j) hk) ho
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

#print axioms Rally.advance
end MIPStar.Connes.Phase3Obstruction
