import Connes.GapFormal.BatchCov
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Dinur/paper/costpacked.tex sec:packed, two short random lists.
Uniform random linear maps kill each nonzero vector with probability
the reciprocal of the number of outputs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Lists
open Signal Wire Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- A surjective linear map carries the uniform law to the uniform law (sec:packed). -/
lemma push {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A → B) (h : ∀ x y, f (x+y) = f x+f y)
    (e : Function.Surjective f) (u : B → ℝ) :
    (Draw.uniform A).E (fun x => u (f x)) = (Draw.uniform B).E u := by
  have m (a : B) : (Draw.uniform A).E (fun x => u (f x+a)) =
      (Draw.uniform A).E (fun x => u (f x)) := by
    obtain ⟨b,rfl⟩ := e a
    simp_rw [← h]
    exact uniform_equiv (Equiv.addRight b) (fun x => u (f x))
  calc
    _ = (Draw.uniform B).E (fun a => (Draw.uniform A).E (fun x => u (f x+a))) := by
      simp only [m,Draw.const]
    _ = _ := by
      rw [Draw.flip]
      exact (Draw.cong _ fun x => uniform_equiv (Equiv.addLeft (f x)) u).trans (Draw.const ..)

variable (K : Type) {V U : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [Fintype U] [Fintype (V →ₗ[K] U)]

/-- A uniform linear map takes any fixed nonzero input to a uniform output (sec:packed). -/
theorem uniform {x : V} (hx : x ≠ 0) (u : U → ℝ) :
    (Draw.uniform (V →ₗ[K] U)).E (fun g => u (g x)) = (Draw.uniform U).E u := by
  refine push (fun g : V →ₗ[K] U => g x) (fun _ _ => rfl) ?_ u
  intro b
  obtain ⟨f,h⟩ := Projective.exists_dual_eq_one K hx
  exact ⟨f.smulRight b,by simp [h]⟩

variable (U) [DecidableEq U]
/-- A uniform linear map kills a nonzero vector with probability reciprocal to the output size
(sec:packed). -/
lemma hit {x : V} (hx : x ≠ 0) :
    (Draw.uniform (V →ₗ[K] U)).E (fun g => if g x = 0 then 1 else 0) =
      (Fintype.card U : ℝ)⁻¹ := by
  rw [uniform K hx (fun z : U => if z = 0 then 1 else 0)]
  simp [Draw.E,Draw.uniform]

/-- Compute the exponential contribution of one zero image (sec:packed). -/
lemma factor {x : V} (hx : x ≠ 0) :
    (Draw.uniform (V →ₗ[K] U)).E (fun g => if g x = 0 then 2 else 1) =
      1+(Fintype.card U : ℝ)⁻¹ := by
  rw [← hit K U hx,← (Draw.uniform (V →ₗ[K] U)).const 1,← Draw.add]
  exact Draw.cong _ fun g => by split <;> norm_num [Draw.const]

#print axioms push
#print axioms uniform
#print axioms factor
end MIPStar.GapFormal.ScalePrice.Lists
