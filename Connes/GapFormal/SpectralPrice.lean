import Connes.GapFormal.SpectralTest
import Connes.GapFormal.IntervalCoords

/-! Dinur/paper/costweighted.tex eq:bothprice. The two real
quadratic completions used in the simultaneous price test. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Channel.Fee
open Leakage Hash

section
set_option maxHeartbeats 1800000

/-- A real binary quadratic form is nonnegative under the minor conditions. -/
lemma positive_form {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (d : 0 ≤ a*c-b^2)
    (x y : ℝ) : 0 ≤ a*x^2+2*b*x*y+c*y^2 := by
  rcases ha.eq_or_lt with e|e
  · subst a
    have hb : b = 0 := by nlinarith only [d,sq_nonneg b]
    rw [hb]
    simpa using mul_nonneg hc (sq_nonneg y)
  apply nonneg_of_mul_nonneg_right _ e
  convert add_nonneg (sq_nonneg (a*x+b*y)) (mul_nonneg d (sq_nonneg y)) using 1
  ring

/-- The adjugate of the completed matrix has nonnegative quadratic form. -/
lemma H_ok (x y : ℝ) :
    0 ≤ h₃*x^2-2*h₂*x*y+h₁*y^2 := by
  obtain ⟨p,q,v⟩ := hh_ok
  have d : 0 ≤ h₃*h₁-(-h₂)^2 := by
    rw [neg_sq,mul_comm]; exact v.le
  convert positive_form q.le p.le d x y using 1
  ring

/-- Quadratic and linear terms in the two auxiliary coordinates. -/
def hform (a b x y : ℝ) :=
  h₁*a^2+2*h₂*a*b+h₃*b^2-2*x*a-2*y*b

/-- Eliminate the two auxiliary coordinates by a Schur complement bound. -/
lemma schur (a b x y : ℝ) :
    -(h₃*x^2-2*h₂*x*y+h₁*y^2) ≤ determinant*hform a b x y := by
  rw [← sub_nonneg]
  convert H_ok (h₁*a+h₂*b-x) (h₂*a+h₃*b-y) using 1
  unfold determinant hform
  ring

variable (t i j a b : ℝ)
/-- Collect all auxiliary terms of the scalar test into one quadratic form. -/
lemma lifted :
    let x := eigenX t i j
    let y := i-x
    test t i j a b =
      margin t*i^2-2*(1-t)*frac t*i*j-frac t*j^2+rateZ*cap t*j^2 +
      K₀*(t*x)^2+ℓ*(t*i)^2 +
      hform a b ((r+b₀)*y+K₀*m*t*x+ℓ*t*i) ((r+d₀)*y/2+ℓ*t*i) := by
  simp only [test,hform,h₁,h₂,h₃]
  ring

end

/-! Three intervals
suffice for the determinant, one for each diagonal. -/
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

/-- Recover the entries of the Schur complement by evaluating on the coordinate
vectors and their sum. -/
def diagX (t : ℝ) := cleared t 1 0
def rawZ (t : ℝ) := cleared t 0 1
def offX (t : ℝ) := (cleared t 1 1 - diagX t - rawZ t)/2
def diagZ (t : ℝ) := edge t * rawZ t + extra t
def discZ (t : ℝ) := diagX t * diagZ t - edge t * (offX t)^2

lemma calcF (t i j : ℝ) :
    cleared t i j = diagX t*i^2+2*offX t*i*j+rawZ t*j^2 := by
  simp only [offX,diagX,rawZ,cleared,fixed,u₁,u₂,mulX]
  ring

/-- Both diagonal coefficients and the determinant satisfy the sign conditions
(eq:bothprice). Normalize before changing coordinates so the same polynomial
works on every subinterval. -/
lemma all_poly (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) (1+ε)) :
    0 ≤ diagX t ∧ 0 ≤ diagZ t ∧ 0 ≤ discZ t := by
  have e : t ≤ 127649/127000 :=
    h.2.trans_eq (by norm_num [ε,scale,m,chi])
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [discZ,diagX,diagZ,offX,rawZ,extra,cleared,fixed,u₁,u₂,mulX,den,shift,edge,
      polyP,determinant,h₁,h₂,h₃,A₀,K₀,c,s,ℓ,m,r,g,d₀,b₀,d,lam,β,scale,numerator,
      Scan.denominator,chi,Prism.factor,rateZ,η]
    ring_nf
  · obtain ⟨u,v,hu,hv,hs,rfl⟩ := intervalCoords h.1 e (by norm_num)
    field_simp
    ring_nf
    positivity
  · obtain ⟨u,v,hu,hv,hs,rfl⟩ := intervalCoords h.1 e (by norm_num)
    field_simp
    ring_nf
    positivity
  rcases le_total t (127649/508000) with l|l
  · obtain ⟨u,v,hu,hv,hs,rfl⟩ := intervalCoords h.1 l (by norm_num)
    field_simp
    ring_nf
    positivity
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := 127649/254000) l e (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Verify the cleared inequality on the kernel using the chosen inverse value. -/
lemma at_zero (i j : ℝ) : 0 ≤ cleared 0 i j + extra 0*cap 0*j^2 := by
  have h : 0 ≤ rawZ 0 + extra 0*100 := by
    norm_num [rawZ,extra,cleared,fixed,u₁,u₂,mulX,den,shift,edge,polyP,
      determinant,h₁,h₂,h₃,A₀,K₀,c,s,ℓ,m,r,g,d₀,b₀,d,lam,β,scale,numerator,
      Scan.denominator,chi,Prism.factor,rateZ,η]
  have z : cleared 0 i j = rawZ 0*j^2 := by
    simp only [rawZ,cleared,fixed,u₁,u₂,mulX,polyP,shift]
    ring
  rw [z,cap,if_pos rfl,← add_mul]
  exact mul_nonneg h (sq_nonneg _)

/-- Verify the cleared inequality on the whole closed spectral interval. -/
theorem tested (t i j : ℝ) (h : t ∈ Set.Icc (0:ℝ) (1+ε)) :
    0 ≤ cleared t i j + extra t*cap t*j^2 := by
  by_cases he : t = 0
  · subst t; exact at_zero i j
  obtain ⟨a,b,c⟩ := all_poly t h
  have v := edge_pos h he
  have d : 0 ≤ edge t*diagX t*diagZ t-(edge t*offX t)^2 := by
    convert mul_nonneg v.le c using 1
    unfold discZ; ring
  have e := positive_form (mul_nonneg v.le a) b d i j
  apply nonneg_of_mul_nonneg_right _ v
  rw [calcF,cap,if_neg he]
  unfold diagZ at e
  convert e using 1
  field_simp
  ring

end

/-! The pointwise real
four-coordinate estimate used after the common insertion. -/
set_option maxHeartbeats 1800000

variable (t i j a b : ℝ) (h : t ∈ Set.Icc (0:ℝ) (1+ε))

include h

/-- Express the scalar test with its positive denominators cleared. -/
lemma denominator_identity :
    den t*(shift t)^2*test t i j a b =
      fixed t i j + den t*(shift t)^2*rateZ*cap t*j^2 +
      den t*hform (shift t*a) (shift t*b) (u₁ t i j) (u₂ t i j) := by
  have h₁ := shift_pos t h.1
  have h₂ := den_pos' h
  rw [lifted]
  simp only [eigenX,margin,hform,fixed,u₁,u₂,show weight t = 1 / shift t by rfl,
    show frac t = polyP t / den t by rfl]
  field_simp
  ring

/-- The four-coordinate spectral test is nonnegative. -/
theorem test_nn : 0 ≤ test t i j a b := by
  have e := tested t i j h
  have d := den_pos' h
  have y := shift_pos t h.1
  have z := hh_ok.2.2
  apply nonneg_of_mul_nonneg_right _ (mul_pos d (pow_pos y 2))
  rw [denominator_identity t i j a b h]
  apply nonneg_of_mul_nonneg_right _ z
  have f := mul_le_mul_of_nonneg_left
    (schur (shift t*a) (shift t*b) (u₁ t i j) (u₂ t i j)) d.le
  unfold cleared extra at e
  linarith only [e,f]

end MIPStar.GapFormal.ScalePrice.Channel.Fee
