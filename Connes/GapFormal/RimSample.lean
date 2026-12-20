import Connes.GapFormal.RimUnion

/-! costpacked.tex. Uniform sums and dependence on a prescribed set. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

/-- Uniform sampling gives the reciprocal alphabet size at a specified outcome (sec:packed). -/
lemma zero_mass {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    (f : A → B) (h : ∀ x y, f (x+y) = f x+f y) (k : Function.Surjective f) :
    (U A).E (fun x => flag (f x = 0)) = (Fintype.card B:ℝ)⁻¹ := by
  rw [Lists.push f h k (fun b => flag (b = 0))]
  simp [Draw.E,Draw.uniform,flag]

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype F] in
/-- A nontrivial linear combination of uniform vectors is uniform at zero (sec:packed). -/
lemma uniform_sum (s : Finset I) (a : ↥s → F) (h : a ≠ 0) :
    (U (I → V)).E (fun w => flag ((∑ i : ↥s, a i • w i) = 0)) = (Fintype.card V:ℝ)⁻¹ := by
  refine zero_mass (fun w : I → V => ∑ i : ↥s, a i • w i) ?_ ?_
  · intro x y
    simp only [Pi.add_apply,smul_add,sum_add_distrib]
  · obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := Function.ne_iff.mp h
    intro v
    refine ⟨fun k => if k = j.val then (a j)⁻¹ • v else 0,?_⟩
    dsimp only
    rw [sum_eq_single j]
    · simp [hj]
    · exact fun i _ hi => by rw [if_neg (fun he => hi (Subtype.ext he)),smul_zero]
    · simp

/-- Linear dependence of the sampled vectors on an index set (sec:packed). -/
def dep (F : Type) [Field F] [Module F V] (s : Finset I) (w : I → V) :=
  ¬ LinearIndependent F (fun i : ↥s => w i)

/-- Union bound the chance of dependence on a fixed index set (sec:packed). -/
lemma singular (F : Type) [Field F] [Fintype F] [Module F V] (s : Finset I) :
    (U (I → V)).E (fun w => flag (dep F s w)) ≤
      (Fintype.card F:ℝ)^s.card*(Fintype.card V:ℝ)⁻¹ := by
  have k : (Fintype.card F:ℝ)^s.card = ↑(univ : Finset (↥s → F)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  rw [k]
  apply union univ (dep F s)
    (fun a w => a ≠ 0 ∧ ∑ i : ↥s, a i • w i = 0)
  · intro w h
    rw [dep,Fintype.linearIndependent_iff] at h
    push Not at h
    obtain ⟨a,ha,i,hi⟩ := h
    exact ⟨a,mem_univ _,fun he => hi (congrFun he i),ha⟩
  · intro a _
    by_cases h : a = 0
    · simp only [h,ne_eq,not_true_eq_false,false_and,no not_false,Draw.const]
      positivity
    · simp only [and_iff_right h]
      exact (uniform_sum s a h).le

#print axioms uniform_sum
#print axioms singular
end MIPStar.GapFormal.ScalePrice.Incidence
