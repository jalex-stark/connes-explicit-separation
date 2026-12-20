import Connes.GapFormal.ScalarRule

/-! Dinur/paper/costmoving.tex, midpoint rule. At a fixed sum the
determinant is concave in the product, so only three edges remain. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
set_option maxHeartbeats 1400000

/-- Cost of the undisplaced center in the paper (sec:moving). -/
def mid (t : ℝ) := t*(t+2)/(4*t-1)

variable {t k p q : ℝ}

/-- Clear the denominator of the midpoint coefficient (sec:moving). -/
lemma mid_eq (ht : 3/2 ≤ t) : mid t * (4*t-1) = t*(t+2) :=
  div_mul_cancel₀ _ (by linarith)

/-- The midpoint coefficient is at least one (sec:moving). -/
lemma mid_one (ht : 3/2 ≤ t) : 1 ≤ mid t := by
  rw [mid,le_div_iff₀ (by linarith)]
  linarith only [sq_nonneg (t-1)]

/-- Diagonal numerator of the midpoint quadratic (sec:moving). -/
private def A (t k p q : ℝ) := 4*k*(1-q)+2*t*p*q*(2-p)-p*(1-p*q)
/-- Off-diagonal numerator for the midpoint test (sec:moving). -/
private def B (t p q : ℝ) := 2*t*(2-p-q+p*q)+1-p*q
/-- Scaled determinant of the midpoint form (sec:moving). -/
private def disc (t k p q : ℝ) := A t k p q*A t k q p-p*q*(B t p q)^2

/-- The diagonal is positive on the stated domain (sec:moving). -/
private lemma A_pos (ht : 3/2 ≤ t) (hk : 1 ≤ k)
    (hp : 0 < p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1) : 0 < A t k p q := by
  have he : 0 < 2*t*(2-p)-(1-p) := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ 2-p by linarith),hu]
  have h : 0 < 4*k-p := by linarith
  have e : A t k p q = (1-q)*(4*k-p)+q*(p*(2*t*(2-p)-(1-p))) := by unfold A; ring
  rw [e]
  rcases hq.eq_or_lt with rfl | hq
  · simpa using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv) h.le)
      (mul_pos hq (mul_pos hp he))

/-- Check the determinant on the equal-input boundary (sec:moving). -/
private lemma disc_same (ht : 3/2 ≤ t) (hk : 1 ≤ k) (he : k*(4*t-1) = t*(t+2))
    (hp : 0 ≤ p) (hu : p ≤ 1) : 0 ≤ disc t k p p := by
  have hd : (2*t+1)^2 ≤ 8*k*(2*t-1) := by
    apply le_of_mul_le_mul_right _ (show 0 < 4*t-1 by linarith)
    linarith only [congrArg (fun r => r*(2*t-1)) he,
      mul_nonneg (show 0 ≤ 12*t-16 by linarith) (show 0 ≤ t by linarith)]
  have h := quadratic (show 0 < 2*t-1 by linarith)
    (b := -(2*t+1)) (d := 2*k) (by rw [neg_sq]; linarith only [hd]) p 1
  have hb : 0 ≤ 2*k+(2*t-1)*p^2-(2*t+1)*p := by linarith only [h]
  have ha := sub_nonneg.mpr hu
  have hk' : 0 ≤ k := by linarith
  have ht' : 0 ≤ t := by linarith
  have e : disc t k p p = 8*(1-p)*(k*(1-p)+p*t)*(2*k+(2*t-1)*p^2-(2*t+1)*p) := by
    unfold disc A B
    ring
  rw [e]
  exact mul_nonneg (by positivity) hb

/-- Interpolate between endpoint values of a concave quadratic (sec:moving). -/
private lemma concave_quad {a b c l r x : ℝ} (ha : a ≤ 0) (hl : l ≤ x) (hr : x ≤ r)
    (u : 0 ≤ a*l^2+b*l+c) (v : 0 ≤ a*r^2+b*r+c) : 0 ≤ a*x^2+b*x+c := by
  rcases (hl.trans hr).eq_or_lt with he | he
  · rwa [le_antisymm (hr.trans_eq he.symm) hl]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr he)
  linarith only [mul_nonneg (sub_nonneg.mpr hr) u,mul_nonneg (sub_nonneg.mpr hl) v,
    mul_nonneg (mul_nonneg (neg_nonneg.mpr ha) (sub_pos.mpr he).le)
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))]

/-- Leading coefficient in the product variable (sec:moving). -/
private def qa (t k : ℝ) := 8*(k+t-2*k*t)
/-- Linear coefficient in the product variable at a fixed sum (sec:moving). -/
private def qb (t k s : ℝ) :=
  s^2*(8*k*t-4*k-4*t^2) + s*(-24*k*t+4*k+16*t^2)+16*k^2+32*k*t-8*k-16*t^2-8*t
/-- Constant coefficient in the product variable at a fixed sum (sec:moving). -/
private def qc (k s : ℝ) := 16*k^2+4*k*s^2+s*(-16*k^2-4*k)

/-- Rewrite the determinant using the sum and product of the two inputs (sec:moving). -/
private lemma as_quad (t k p q : ℝ) :
    disc t k p q = qa t k*(p*q)^2+qb t k (p+q)*(p*q)+qc k (p+q) := by
  unfold disc A B qa qb qc
  ring

/-- The midpoint determinant is nonnegative throughout the domain (sec:moving). -/
private lemma disc_nn (ht : 3/2 ≤ t) (hk : 1 ≤ k) (he : k*(4*t-1) = t*(t+2))
    (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1) : 0 ≤ disc t k p q := by
  have ha : qa t k ≤ 0 := by
    unfold qa
    linarith only [ht,mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*t-1 by linarith)]
  have h := disc_same ht hk he (p := (p+q)/2) (by positivity) (by linarith)
  rw [as_quad,show (p+q)/2+(p+q)/2=p+q by ring] at h
  rw [as_quad]
  have hr : p*q ≤ (p+q)/2*((p+q)/2) := by linarith only [sq_nonneg (p-q)]
  by_cases hs : p+q ≤ 1
  · apply concave_quad ha (mul_nonneg hp hq) hr _ h
    have e : 0 ≤ 4*k*(4*k-(p+q))*(1-(p+q)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    unfold qc
    linarith only [e]
  · let r := p+q-1
    have h₀ : 0 ≤ r := by unfold r; linarith
    have h₁ : r ≤ 1 := by unfold r; linarith
    have hh : 0 ≤ disc t k r 1 := by
      have h' : 0 ≤ 8*r^2*(1-r)*t*(k-1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₁))
          (by linarith)) (sub_nonneg.mpr hk)
      unfold disc A B
      linarith only [h',congrArg (fun z => z*(r*(1-r)^2)) he]
    rw [as_quad,mul_one,show r+1=p+q from sub_add_cancel _ _] at hh
    apply concave_quad ha _ hr hh h
    unfold r
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

/-- Both constraints for every midpoint slope used here, including P alone (sec:moving). -/
theorem midpoint (ht : 3/2 ≤ t) : Scalar t (mid t) 0 := by
  intro p q hp hu hq hv u v
  have hk := mid_one ht
  have hd := disc_nn ht hk (mid_eq ht) hp.le hu hq.le hv
  have hx : (-2*B t p q)^2 ≤ 4*(A t (mid t) p q/p)*(A t (mid t) q p/q) := by
    field_simp
    unfold disc at hd
    linarith only [hd]
  have h := quadratic (div_pos (A_pos ht hk hp hu hq.le hv) hp) hx u v
  refine ⟨(u+v)/2,?_,by simp⟩
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 4)
  refine h.trans_eq ?_
  unfold A B
  field_simp
  ring

#print axioms midpoint
end MIPStar.GapFormal.Moving
