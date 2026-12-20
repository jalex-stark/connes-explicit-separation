import Connes.GapFormal.Correlated
import Connes.Dinur.Rate

/-! Dinur/paper/correl.tex, eq:update. Convert the sharp game recurrence into the
scaled hypotheses used by the checked integer witnesses in Rate.lean. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Block Real
set_option maxHeartbeats 1200000

/-- Convert the two one-step estimates into scaled variables (eq:update). -/
private lemma scale_move {r δ k k' m γ t : ℝ} (hd : 0 < δ) (hm : 0 < m)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hg : 0 ≤ γ) (ht : 0 < t)
    (h : √δ ≤ √r + √(γ*k/t)) (he : r ≤ k'-k) :
    (m*√r / √δ)^2 ≤ m*(m*k'/δ - m*k/δ) ∧
    (max 0 (m - m*√r/√δ))^2*t ≤ γ*m*(m*k/δ) := by
  have hs := Real.sqrt_pos.mpr hd
  constructor
  · rw [div_pow, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hd.le]
    field_simp
    linarith only [he]
  · have h₀ : 0 ≤ γ*k/t := div_nonneg (mul_nonneg hg hk) ht.le
    have hh : max 0 (m - m * √r / √δ) ≤ m * √(γ*k/t) / √δ := by
      apply max_le (by positivity)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hs]
      linarith only [mul_le_mul_of_nonneg_left h hm.le]
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_max_left _ _) hh 2) ht.le)
    rw [div_pow, mul_pow, Real.sq_sqrt h₀, Real.sq_sqrt hd.le]
    field_simp
    exact le_of_eq (by ring)

variable {n A B : ℕ}

/-- The first step supplies the initial lower bound for the scaled sequence (eq:update). -/
private lemma scale_start {x d : ℕ → ℝ} (h : Rate.Bounds A B n x d)
    (hn : 0 < n) (hb : 0 < B) (he : x 0 = 0) : (M:ℝ) ≤ x 1 := by
  obtain ⟨h₁,h₂⟩ := h 0 hn
  have hm : 0 < (M:ℝ) := by exact_mod_cast Mpos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  simp only [he, Nat.cast_zero, sub_zero, mul_zero] at h₁ h₂
  have e := nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left h₂ hb') hn'
  have he' : (M:ℝ) ≤ d 0 := by
    have hh := le_max_right (0:ℝ) (M - d 0)
    nlinarith only [e, hh]
  apply le_of_mul_le_mul_left _ hm
  exact (pow_two (M:ℝ)).symm.le.trans ((pow_le_pow_left₀ hm.le he' 2).trans h₁)

/-- The change of variables in eq:update uses only survival at each layer.
It applies to a nonconstant list of comparison games as well as to a power. -/
theorem scale_sequence (p : ℕ → ℝ) {ρ δ : ℝ}
    (h₀p : p 0 = 1) (mono : Antitone p) (hs : 0 < p n) (hd : 0 < δ)
    (hu : ρ < 1) (hb : 0 < B) (hg : 2/(1-ρ) ≤ (A:ℝ)/B) (hn : 0 < n)
    (step : ∀ i : ℕ, i < n → 0 < p i →
      √δ ≤ √(1-p (i+1)/p i) + √(2/(1-ρ)*(-Real.log (p i))/((n:ℝ)-i))) :
    ∃ x d : ℕ → ℝ, Rate.Bounds A B n x d ∧ Monotone x ∧ x 0 = 0 ∧
      (M:ℝ) ≤ x 1 ∧ x n = (M:ℝ) * (-Real.log (p n)) / δ := by
  let k := fun i => -Real.log (p (min i n))
  let x := fun i => (M:ℝ)*k i/δ
  let d := fun i => (M:ℝ)*√(1-p (i+1)/p i) / √δ
  have hm : 0 < (M:ℝ) := by exact_mod_cast Mpos
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  have hp (i : ℕ) (hi : i ≤ n) : 0 < p i :=
    hs.trans_le (mono hi)
  have hk : Monotone k := fun i j hij => neg_le_neg
    (Real.log_le_log (hp _ (min_le_right j n)) (mono (min_le_min hij le_rfl)))
  have hx : Monotone x := fun i j hij => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hk hij) hm.le) hd.le
  have h₀ : k 0 = 0 := by simp [k,h₀p]
  have init : x 0 = 0 := by simp only [x,h₀,mul_zero,zero_div]
  have bounds : Rate.Bounds A B n x d := by
    intro i hi
    have he : k i = -Real.log (p i) := by simp only [k, min_eq_left hi.le]
    have ht' : 0 < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
    have hr' : 0 ≤ 1 - p (i+1)/p i :=
      sub_nonneg.mpr ((div_le_one (hp i hi.le)).mpr (mono (Nat.le_succ _)))
    have hstep := step i hi (hp i hi.le)
    have hlog : 1 - p (i+1)/p i ≤ k (i+1) - k i := by
      simp only [k, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      exact Power.log_step (hp _ hi.le) (hp _ hi)
    have hcost : 0 ≤ k i := h₀.symm.le.trans (hk (Nat.zero_le _))
    have hroot : √δ ≤ √(1 - p (i+1) / p i) + √(2/(1-ρ)*k i/((n:ℝ)-i)) := by
      rw [he]
      exact hstep
    obtain ⟨h₁,h₂⟩ := scale_move hd hm hr' hcost (div_nonneg (by norm_num)
      (sub_nonneg.mpr hu.le)) ht' hroot hlog
    refine ⟨h₁, ?_⟩
    have hw := h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg hm.le) (div_nonneg (mul_nonneg hm.le hcost) hd.le))
    apply (le_div_iff₀ hb').mp
    exact hw.trans_eq (by ring)
  refine ⟨x,d,bounds,hx,init,scale_start bounds hn hb init,?_⟩
  simp only [x,k,min_self]

variable {X Y U V ι κ : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty U] [Nonempty V] {G : Game X Y U V} {ρ δ : ℝ}

/-- Any positive-score joint strategy has a scaled log-survival process satisfying the exact
input inequalities of the integer schedule verifier (eq:update). -/
theorem scaled_process (cmp : Comparison G) (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1 - δ) (hd : 0 < δ) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (hb : 0 < B) (hg : 2/(1-ρ) ≤ (A:ℝ)/B)
    (hn : 0 < n) (S : Play n X Y U V ι κ) (hs : 0 < (G.pow n).winProb S.corr) :
    ∃ x d : ℕ → ℝ, Rate.Bounds A B n x d ∧ Monotone x ∧ x 0 = 0 ∧
      (M:ℝ) ≤ x 1 ∧ x n = (M:ℝ) * (-Real.log ((G.pow n).winProb S.corr)) / δ := by
  have h := scale_sequence (chances G S) (chances_zero S ht) (chances_mono S G)
    (hs.trans_eq (chances_all S G).symm) hd hu hb hg hn
    (fun _ hi => correlated_step S cmp ht hq hd.le mc hr hu hi)
  simpa only [chances_all] using h

#print axioms scale_sequence
#print axioms scaled_process
end MIPStar.GapFormal
