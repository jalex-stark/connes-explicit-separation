import Deprecated.Connes.Phase3Obstruction.Shade
import Deprecated.Connes.Phase3Obstruction.RallyEnd

/-! Schedule different thresholds at different cuts. Each area and
the corresponding inflation factor are certified by integer arithmetic. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 760000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {X P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ} {a s t : ℝ}

def massNum (m : ℕ) :=
  if m < 50 then 4999-m^2 else (100-m)^2-1

theorem massEq (hm : 1 ≤ m) (hu : m < 99) :
    1/100 ≤ (m:ℝ)/100 ∧ (m:ℝ)/100 < 99/100 ∧
    0 < area (m/100) ∧ ((massNum m):ℝ) = 20000*area (m/100) := by
  have e : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have u : (m:ℝ) < 99 := by exact_mod_cast hu
  refine ⟨by linarith, by linarith, ?_,?_⟩
  · unfold area
    split <;> rename_i h <;> nlinarith only [e,u,h]
  · unfold massNum area
    by_cases h : m < 50
    · have v : m^2 ≤ 4999 := (Nat.pow_le_pow_left h.le _).trans (by decide)
      have a : (m:ℝ) < 50 := by exact_mod_cast h
      rw [if_pos h,if_pos (by linarith),Nat.cast_sub v]
      push_cast
      ring
    · have v : 1 ≤ (100-m)^2 := (show 1 ≤ 1^2 by decide).trans
        (Nat.pow_le_pow_left (by omega) _)
      have a : 50 ≤ (m:ℝ) := by exact_mod_cast (le_of_not_gt h)
      rw [if_neg h,if_neg (by linarith),Nat.cast_sub v,Nat.cast_pow,
        Nat.cast_sub (by omega : m ≤ 100)]
      push_cast
      ring

theorem Fleet.transfer (h : Fleet B n k s X) (hy : a • Q ≤ X) (ha : 0 < a) (hv : s^2 ≤ a*t^2) :
    Fleet B n k t Q := by
  intro i hi j
  have z := ((sound_block B n).pow i).mono hy
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at z
  have u := slotPositive B n j (sub_nonneg.mpr z)
  rw [map_sub,map_smul,smul_eq_mul] at u
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mp u) (factorPos j),h i hi j,hv]

theorem Rally.shade (h : Rally B n P Q r k e q (l+1))
    (hn : n = 150000) (xs : List ℕ)
    (ht : r ≤ 165 ∧ 1 ≤ q ∧ xs.length+j ≤ k ∧ runs q e z xs = true ∧
       b = provision xs.length e q ∧ 1000*z ≤ b ∧ 1 ≤ m ∧ m < 99 ∧
       10020*z*b ≤ massNum m*f^2 ∧ 100*q^2 ≤ m*w^2 ∧
       l+1 ≤ r ∧ 100*b ≤ 2^(r-(l+1))) :
    ∃ R, Rally B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,h₁,h₂,hf,hw,hl,hm⟩ := ht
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
  obtain ⟨ha',hu,hp',hA⟩ := massEq h₁ h₂
  obtain ⟨R,hp,ho,hd,he⟩ := shadeCut _ h.proj hx
    (trackSteps xs hv hc h₀ h.energy) hz' (courseTravel hc h.energy) ha' hu
  refine ⟨R,hp,Real.sqrt_le_iff.mpr ⟨?_,?_⟩,?_,?_⟩
  · exact mul_nonneg (by positivity) h₀
  · have t : 10020*(z:ℝ)*b ≤ massNum m*(f:ℝ)^2 := by exact_mod_cast hf
    rw [hA] at t
    apply (mul_le_mul_iff_right₀ hp').mp
    apply he.trans
    change 501/1000 * (z*a) * (b*a) ≤ area (m/100)*(f*a)^2
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg a)]
  · apply Fleet.transfer (h.mass.shift (i:=xs.length) (l:=j) hk) ho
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

#print axioms Rally.shade
end MIPStar.Connes.Phase3Obstruction
