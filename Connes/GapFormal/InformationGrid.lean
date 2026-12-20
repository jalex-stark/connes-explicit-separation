import Connes.GapFormal.HankelIndependent
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Dinur/paper/costdirections.tex. Restriction to a Cartesian grid
in any direction basis preserves independence of the product labels. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Polynomial
open scoped Polynomial

open Adjacent
variable (E : Fin 15 ↪ F)

variable [Fintype F]

include E in
/-- Fifteen distinct zeros force a degree-fourteen function to vanish (sec:directions). -/
lemma on_nodes {f : F → F} (h : Degree 14 f) (k : ∀ i, f (E i) = 0) (t) : f t = 0 := by
  obtain ⟨p,hp,r⟩ := h
  by_cases z : p = 0
  · rw [← r,z,eval_zero]
  have e : univ.image E ⊆ univ.filter (fun x => p.eval x = 0) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(r _).trans (k i)⟩
  have y := (card_le_card e).trans (root_set z hp)
  rw [card_image_of_injective _ E.injective,card_univ,Fintype.card_fin] at y
  omega

/-- Successive coordinate interpolation propagates vanishing from the whole grid
(sec:directions). -/
lemma vanishes {f : Point F → F} (h : Individual 14 f) (e : ∀ i, f (grid E i) = 0)
    (x : Point F) : f x = 0 := by
  have t (S : Finset (Fin 18)) (z : Point F) (k : ∀ i, i ∉ S → z i ∈ Set.range E) :
      f z = 0 := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      choose a ha using fun i => k i (notMem_empty _)
      rw [show z = grid E a from funext fun i => (ha i).symm]
      exact e _
    | @insert i S _ ih =>
      have b (a : Fin 15) : f (Function.update z i (E a)) = 0 := by
        refine ih _ fun j hj => ?_
        by_cases hj' : j = i
        · subst j; rw [Function.update_self]; exact ⟨a,rfl⟩
        rw [Function.update_of_ne hj']
        exact k j (by simp [hj,hj'])
      simpa using on_nodes E (h i z) b (z i)
  exact t univ x (fun i hi => (hi (mem_univ _)).elim)

omit [Fintype F] in
/-- A finite linear combination of legal functions is legal (sec:directions). -/
theorem combine {I : Type} [Fintype I] {u : I → Point F → F}
    (h : ∀ i, Legal (u i)) (a : I → F) :
    Legal (fun x => ∑ i, u i x*a i) := by
  intro x s
  exact Degree.sum (v:=fun i t => u i (x+t • direction s)*a i)
    fun i => (h i x s).mul (Degree.const 0 _)

/-- Matrix of the determinant labels evaluated at the charted grid points (sec:directions). -/
def evaluations (s : Fin 18 ↪ F) : Matrix Grid Exponent F :=
  Matrix.of fun i a => label a (chart s (grid E i))

/-- Restricting the label family to this grid preserves linear independence (sec:directions). -/
theorem free (s : Fin 18 ↪ F) (q : Fintype.card F = 2^18) :
    LinearIndependent F (evaluations E s).col := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => no_relation E c q ?_
  let f : Point F → F := fun x => ∑ a, label a x*c a
  have z (i) : f (chart s (grid E i)) = 0 := by
    have eq := congrFun hc i
    simpa only [f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,evaluations,
      Matrix.col,Matrix.of_apply,Pi.zero_apply] using eq
  intro x
  have w := vanishes E (coordinates s (combine legal c)) z ((chart s).symm x)
  simpa only [LinearEquiv.apply_symm_apply,mul_comm] using w

#print axioms vanishes
#print axioms combine
#print axioms free
end MIPStar.GapFormal.ScalePrice.Codes
