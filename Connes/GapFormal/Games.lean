import Connes.Amplify.Lower
import Connes.Dinur.Power

/-! Game-level interfaces for Dinur/paper/game.tex, ticketpremise.tex (subspace.tex, sec:input)
and correl.tex, lem:correlated. -/
noncomputable section
namespace MIPStar.GapFormal
open Finset

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- In paper/ticketpremise.tex each pair of questions has an equality test. A single finite
codomain suffices by taking the disjoint union of the finitely many codomains (sec:input). -/
def Comparison (G : Game X Y A B) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (f : X → Y → A → C) (g : X → Y → B → C),
    ∀ x y a b, G.V x y a b = true ↔ f x y a = g x y b

/-- Expectation over the actual normalized question law (sec:input). -/
def avg (G : Game X Y A B) (v : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, G.μ x y * v x y

/-- Real centered maximal correlation bound in paper/power.tex, lem:expose.
Zero marginals do not need to be removed. -/
def Correlation (G : Game X Y A B) (ρ : ℝ) : Prop :=
  ∀ (f : X → ℝ) (g : Y → ℝ), avg G (fun x _ => f x) = 0 →
    avg G (fun _ y => g y) = 0 →
    |avg G (fun x y => f x * g y)| ≤
      ρ * Real.sqrt (avg G (fun x _ => f x ^ 2)) * Real.sqrt (avg G (fun _ y => g y ^ 2))

/-- paper/game.tex. A perfect commuting strategy is preserved on all independent powers,
including the empty power. The underlying product uses completed Hilbert tensor products
(sec:input). -/
theorem perfect_power [Nonempty A] [Nonempty B] (G : Game X Y A B)
    (hc : G.coValue = 1) (n : ℕ) : (G.pow n).coValue = 1 := by
  obtain ⟨H, _, _, _, S, h⟩ := G.coValue_attained
  exact Connes.Amplify.perfect_pow G S (h.trans hc) n

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- The repeated comparison compares the tuple of summaries, paper/power.tex, thm:rate. -/
theorem comparison_power (G : Game X Y A B) (h : Comparison G) (n : ℕ) :
    Comparison (G.pow n) := by
  obtain ⟨C, _, f, g, e⟩ := h
  refine ⟨Fin n → C, inferInstance, fun x y a i => f (x i) (y i) (a i),
    fun x y b i => g (x i) (y i) (b i), ?_⟩
  intro x y a b
  simp only [Game.pow, decide_eq_true_eq, e, funext_iff]

#print axioms perfect_power
#print axioms comparison_power
end MIPStar.GapFormal
