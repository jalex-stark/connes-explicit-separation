import Connes.GapFormal.PriceQuadratic
import Connes.GapFormal.IntervalCoords

/-! Dinur/paper/costweighted.tex eq:bothprice. Three intervals
suffice for the determinant, one for each diagonal. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Channel.Fee
open Leakage Hash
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

/-- Verify the cleared inequality on the kernel using the chosen inverse value (eq:bothprice). -/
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

/-- Verify the cleared inequality on the whole closed spectral interval (eq:bothprice). -/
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

end MIPStar.GapFormal.ScalePrice.Channel.Fee
