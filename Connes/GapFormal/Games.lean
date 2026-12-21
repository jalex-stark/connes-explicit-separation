import LeanMipstar.ParRep.Pow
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

/-- Realized commuting correlations. Only limits of their finite probability
tables are needed to transfer upper bounds, even when the value is one. -/
def plays (X Y A B : Type) [Fintype A] [Fintype B] : Set (Corr X Y A B) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (S : CoStrategy X Y A B H), S.corr = p}

variable (G : Game X Y A B) {p : Corr X Y A B}

/-- The winning event is a fixed linear statistic of the table. -/
lemma win_continuous : Continuous G.winProb := by
  unfold Game.winProb
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ =>
    continuous_const.mul (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_)
  split <;> fun_prop

/-- Value bounds are closed under entrywise limits of commuting correlations. -/
lemma win_limit (hp : p ∈ closure (plays X Y A B)) : G.winProb p ≤ G.coValue := by
  refine closure_minimal ?_ (isClosed_le (win_continuous G) continuous_const) hp
  rintro _ ⟨_, _, _, _, S, rfl⟩
  exact G.le_coValue S

/-- Maximize on the closure in the unit cube. No realization of the limit
on a Hilbert space is needed for the product and mixture arguments. -/
lemma perfect_limit [Nonempty A] [Nonempty B] (hc : G.coValue = 1) :
    ∃ p ∈ closure (plays X Y A B), p.IsProb ∧ G.winProb p = 1 := by
  have law : plays X Y A B ⊆ {p | p.IsProb} := by
    rintro _ ⟨_, _, _, _, S, rfl⟩
    exact S.corr_isProb
  have cube : plays X Y A B ⊆ Set.Icc 0 1 := by
    intro q h
    have u := law h
    refine ⟨u.nonneg, fun x y a b => ?_⟩
    change q x y a b ≤ 1
    rw [← u.sum_eq_one x y]
    exact le_trans (single_le_sum (fun j _ => u.nonneg x y a j) (mem_univ b))
      (single_le_sum (fun i _ => sum_nonneg fun j _ => u.nonneg x y i j) (mem_univ a))
  have compact := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal cube isClosed_Icc)
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  let S := (QStrategy.ofDet (fun _ : X => a) (fun _ : Y => b)).toCo
  have ne : (plays X Y A B).Nonempty := ⟨_,_,_,_,_,S,rfl⟩
  obtain ⟨q,hq,hmax⟩ := compact.exists_isMaxOn ne.closure (win_continuous G).continuousOn
  have u : q.IsProb := by
    refine ⟨fun x y a b => (closure_minimal cube isClosed_Icc hq).1 x y a b, ?_⟩
    intro x y
    exact closure_minimal (fun p hp => (law hp).sum_eq_one x y)
      (isClosed_eq (by fun_prop) continuous_const) hq
  refine ⟨q,hq,u,le_antisymm (G.winProb_le_one u) ?_⟩
  rw [← hc]
  exact G.coValue_le (G.winProb_nonneg u) fun _ _ _ _ T =>
    hmax (subset_closure ⟨_,_,_,_,T,rfl⟩)

/-- A game of value one has a nonzero question law. -/
lemma nonzero_of_perfect (hc : G.coValue = 1) : G.total ≠ 0 := by
  intro h
  have hz : G.coValue ≤ 0 :=
    G.coValue_le le_rfl fun _ _ _ _ S => by simp [Game.winProb,Game.μ,h]
  exact one_pos.not_ge (hc ▸ hz)

end MIPStar.GapFormal
