module

public import Connes.OneMatch.Power
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section
/-! Choose the largest nontrivial short-power defect on each rectangle. -/
namespace MIPStar.Connes.OneMatch

open Matrix ThomGame.Analysis Crown Finset
open Terminal (Window)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ}

def Edge (W : Fin h → UnitaryMatrix m) (n : ℕ) (A B : CMatrix m) (u : ℝ) : Prop :=
  ∃ b : ℝ, u = 1-b ∧ 1/2 < b ∧ b < 1 ∧
    ∃ X : CMatrix m, X ≠ 0 ∧ A*X = X ∧ X*B = X ∧ heat W n X = (b:ℂ) • X

theorem finite (W : Fin h → UnitaryMatrix m) (n : ℕ) (A B : CMatrix m) :
    Set.Finite {u | Edge W n A B u} := by
  refine ((Module.End.finite_hasEigenvalue (heat W n)).image (fun z : ℂ => 1-z.re)).subset ?_
  rintro u ⟨b,rfl,_,_,X,hx,_,_,he⟩
  exact ⟨b,Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩),rfl⟩

theorem peak (W : Fin h → UnitaryMatrix m) (n : ℕ) (A B : CMatrix m) :
    ∃ u : ℝ, 0 ≤ u ∧ (0 < u → Edge W n A B u) ∧ (∀ v, Edge W n A B v → v ≤ u) := by
  let s := insert (0:ℝ) {u | Edge W n A B u}
  have fs : s.Finite := (finite W n A B).insert _
  have hm : 0 ∈ s := Set.mem_insert _ _
  obtain ⟨u,hu,hmax⟩ := Set.exists_max_image s id fs ⟨0,hm⟩
  refine ⟨u,hmax 0 hm,?_,fun v hv => hmax v (Set.mem_insert_of_mem _ hv)⟩
  exact fun h => (Set.mem_insert_iff.mp hu).resolve_left h.ne'

variable [NeZero m] [NeZero h]

theorem diagonal (P : MatrixScalarGapPartition W g)
    (hσ : matrixScalarMixingError P.E (heat W n) ≤ 1/64)
    (i : Fin P.n) (u : ℝ) : ¬ Edge W n (P.E i) (P.E i) u := by
  rintro ⟨b,_,hb,hb',X,hx,hl,hr,he⟩
  rcases matrixScalarMixingError_diagonal_eigenvalue (heat W n)
    (matrixLazyMarkov_pow_trace W n) P.E i X hx hl hr b he with hv|hv
  · linarith only [hb',hv]
  linarith only [hb,(le_abs_self _).trans (hv.trans hσ)]

theorem costs (P : MatrixScalarGapPartition W g)
    (hσ : matrixScalarMixingError P.E (heat W n) ≤ 1/64) :
    ∃ a : Fin P.n → Fin P.n → ℝ, (∀ i j, 0 ≤ a i j) ∧
      (∀ i, a i i ≤ 0) ∧ (∀ i j, 0 < a i j → Edge W n (P.E i) (P.E j) (a i j)) ∧
      (∀ i j u, Edge W n (P.E i) (P.E j) u → u ≤ a i j) := by
  choose a hn hh hm using fun i j => peak W n (P.E i) (P.E j)
  exact ⟨a,hn,fun i => le_of_not_gt fun h => diagonal P hσ i _ (hh i i h),hh,hm⟩

end
end MIPStar.Connes.OneMatch
