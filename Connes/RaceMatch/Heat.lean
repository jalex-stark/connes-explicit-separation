module

public import Connes.ShortBand.Heat
public import Connes.RaceMatch.Mixing

@[expose] public section
/-! The rectangular conditions for the two finite Markov powers. -/
namespace MIPStar.Connes.RaceMatch
open ThomGame.Analysis ShortPole ShortLine Finset
open Bands (mass mass_pos mass_mono exchange gram subtract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

open Terminal (Window)
open ShortBand (active iterate)
open Crown

variable {h n : ℕ} {W : Fin h → UnitaryMatrix m} {w : Window} {g : ℝ}

variable [NeZero h]

def first (hw : Works w g) (P : MatrixScalarGapPartition W g)
    (hne : ∀ i, P.E i ≠ 0) : Frame m (Fin P.n) :=
  ⟨matrixMarkovPowerCP W w.steps,P.E,matrixLazyMarkov_pow_one _ _,
   matrixLazyMarkov_pow_trace _ _,matrixLazyMarkov_pow_pairing _ _,active W w,P.projection,
   hne,P.markov_pow_bimodule _,short hw P hne⟩

def second (hw : Works w g) (P : MatrixScalarGapPartition W g)
    (hne : ∀ i, P.E i ≠ 0) : Sweep (first hw P hne) :=
  ⟨matrixMarkovPowerCP W w.total,matrixLazyMarkov_pow_one _ _,
   matrixLazyMarkov_pow_trace _ _,matrixLazyMarkov_pow_pairing _ _,P.markov_pow_bimodule _,
   iterate W w⟩

theorem band_of_edge (hw : Works w g) (P : MatrixScalarGapPartition W g)
    (hne : ∀ i, P.E i ≠ 0) {i j : Fin P.n} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ u, OneMatch.Edge W w.steps (P.E i) (P.E j) u → u ≤ 8/9*r) :
    Band (first hw P hne) i j r := by
  intro b X hx hl ht he
  change heat W w.steps X = (b:ℂ) • X at he
  have h' := he
  rw [Complex.coe_smul] at h'
  have hp : 0 ≤ b := Refine.eigen_nonneg W w.steps_even (k:=1) hx (by rwa [mul_one])
  have hu := (le_abs_self b).trans (matrixUCP_real_eigenvalue_abs_le_one
    (matrixMarkovPowerCP W w.steps) (matrixLazyMarkov_pow_one _ _)
      (matrixLazyMarkov_pow_trace _ _) b X hx he)
  by_cases hb : b ≤ 1/2
  · exact Or.inl ((abs_of_nonneg hp).trans_le hb)
  refine Or.inr ⟨?_,hu⟩
  rcases hu.eq_or_lt with hu|hu
  · linarith only [hr,hu]
  have hh := h (1-b) ⟨b,rfl,not_le.mp hb,hu,X,hx,hl,ht,he⟩
  linarith only [hh]

end
end MIPStar.Connes.RaceMatch
