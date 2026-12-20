import Connes.GapFormal.SevenProjection

/-! Dinur/paper/costweighted.tex. Relative two-column calculation.
For proportional differences the norm term makes the second column
independent. Otherwise the two trace functionals already suffice. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [CharP F 2]

variable [Fintype F] (q : Fintype.card F = 2^18)

/-- Increment of the relative norm under a translation (sec:weighted). -/
def step (x u : F) := norm q (x+u)-norm q x
/-- Trace and norm contributions to the compressed difference (sec:weighted). -/
def column (x u : F) (w : F × K F) := tr q (w.1*u)+w.2*step q x u

/-- The norm increment separates nontrivially proportional translations (sec:weighted). -/
lemma cross (x u : F) (c : K F) :
    step q x (c*u)-c*step q x u = (c^2-c)*norm q u := by
  apply Subtype.ext
  simp only [step,norm,Subfield.coe_sub,Subfield.coe_mul,pow_two,
    map_add,map_mul,fixed_bar]
  ring

/-- Two independent field differences allow arbitrary simultaneous trace readings (sec:weighted). -/
lemma trace_pair {u v : F} (hu : u ≠ 0) (h : tr q (v/u) ≠ 0) (a b : K F) :
    ∃ r : F, tr q (r*u) = a ∧ tr q (r*v) = b := by
  obtain ⟨s,hs⟩ := onto q a
  let t := (b-tr q (s*(v/u)))/tr q (v/u)
  refine ⟨(s+t)/u,?_,?_⟩
  · rw [div_mul_cancel₀ _ hu,add,vanishes,hs,add_zero]
  · rw [show (s+(t:F))/u*v = (s+t)*(v/u) by ring,add_mul,add,linear]
    unfold t
    rw [div_mul_cancel₀ _ h,add_sub_cancel]

/-- A single nonzero difference allows every trace value (sec:weighted). -/
lemma one_col {u : F} (hu : u ≠ 0) (a : K F) :
    ∃ r : F, tr q (r*u) = a := by
  obtain ⟨s,hs⟩ := onto q a
  exact ⟨s/u,by rw [div_mul_cancel₀ _ hu,hs]⟩

/-- The norm coefficient separates the two columns when the differences are proportional
(sec:weighted). -/
lemma proportional (x : F) {u : F} (hu : u ≠ 0) (c : K F) (hc : c ≠ 0)
    (hc' : c ≠ 1) (a b : K F) :
    ∃ w, column q x u w = a ∧ column q x (c*u) w = b := by
  have h : step q x (c*u)-c*step q x u ≠ 0 := by
    rw [cross,show c^2-c = c*(c-1) by ring]
    exact mul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr hc')) (norm_ne q hu)
  let t := (b-c*a)/(step q x (c*u)-c*step q x u)
  obtain ⟨r,hr⟩ := one_col q hu (a-t*step q x u)
  have k : t*(step q x (c*u)-c*step q x u) = b-c*a := div_mul_cancel₀ _ h
  refine ⟨(r,t),?_,?_⟩
  · simp only [column,hr,sub_add_cancel]
  · simp only [column,show r*((c:F)*u) = c*(r*u) by ring,linear,hr]
    linear_combination k

/-- Any two distinct nonzero translations give a surjective pair of readings (sec:weighted). -/
theorem two_col (x : F) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (e : v ≠ u) :
    Function.Surjective (fun w => (column q x u w,column q x v w)) := by
  rintro ⟨a,b⟩
  by_cases h : tr q (v/u) = 0
  · let c : K F := ⟨v/u,(kernel q _).mp h⟩
    have hc : c ≠ 0 := fun w => div_ne_zero hv hu (Subtype.ext_iff.mp w)
    have h1 : c ≠ 1 := fun w => e ((div_eq_one_iff_eq hu).mp (Subtype.ext_iff.mp w))
    obtain ⟨w,f,g⟩ := proportional q x hu c hc h1 a b
    rw [show (c:F)*u = v from div_mul_cancel₀ _ hu] at g
    exact ⟨w,Prod.ext f g⟩
  obtain ⟨r,f,g⟩ := trace_pair q hu h a b
  exact ⟨(r,0),by simp [column,f,g]⟩

#print axioms cross
#print axioms proportional
#print axioms two_col
end MIPStar.GapFormal.ScalePrice.Hash
