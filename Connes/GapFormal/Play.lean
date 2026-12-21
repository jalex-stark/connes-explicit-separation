import Connes.GapFormal.Samples
import Connes.Dinur.BridgeJoin.Predicate

/-! Dinur/paper/power.tex, thm:rate. A repeated strategy has a joint answer on the
whole string. The event at a set of coordinates is defined on this very same play. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped Classical MatrixOrder
set_option maxHeartbeats 1000000

/-- Notation for an ordinary QStrategy for Game.pow (thm:rate). -/
abbrev Play (n : ℕ) (X Y A B ι κ : Type) [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] :=
  QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ι κ

variable {n : ℕ} {X Y A B ι κ : Type}

/-- Acceptance of all coordinates in T (thm:rate). -/
def AllAt (G : Game X Y A B) (T : Finset (Fin n)) (z : Sample n X Y)
    (u : Fin n → A) (v : Fin n → B) : Prop :=
  ∀ i ∈ T, G.V (z i).1 (z i).2 (u i) (v i) = true

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)

/-- Probability of the tested comparison event, before conditioning (thm:rate). -/
def survive (T : Finset (Fin n)) : ℝ :=
  expect G fun z => ∑ u, ∑ v, if AllAt G T z u v then
    S.corr (fun i => (z i).1) (fun i => (z i).2) u v else 0

/-- Survival on all positions is the actual repeated-game score (thm:rate). -/
theorem survive_all : survive G S univ = (G.pow n).winProb S.corr := by
  rw [survive, expect_split, Game.winProb]
  simp only [AllAt, Finset.mem_univ, forall_const, Game.pow, decide_eq_true_eq]

section
variable {O P K : Type} [Fintype O] [Fintype P] [Fintype K] [DecidableEq K]
  [DecidableEq A] [DecidableEq B]

omit [Fintype X] [Fintype Y] [DecidableEq ι] [DecidableEq κ] in
/-- Group the full outcome by its matched label and by the answer at the fresh coordinate
(thm:rate). -/
lemma reject_group (ψ : ι × κ → ℂ) (E : O → Op ι) (F : P → Op κ)
    (s : O → K) (t : P → K) (f : O → A) (g : P → B) (V : A → B → Bool) :
    (∑ k, ∑ a, ∑ b, if V a b then 0 else
      pair ψ (group E (fun u => (s u, f u)) (k,a))
        (group F (fun v => (t v, g v)) (k,b))) =
    ∑ u, ∑ v, if s u = t v then
      (if V (f u) (g v) then 0 else pair ψ (E u) (F v)) else 0 := by
  let r k a b := pair ψ (group E (fun u => (s u, f u)) (k,a))
    (group F (fun v => (t v, g v)) (k,b))
  let bad := fun a b => !(V a b)
  have he (k : K) : (∑ a, ∑ b, if V a b then 0 else r k a b) = mass (r k) bad := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold bad
    cases V a b <;> rfl
  change (∑ k, ∑ a, ∑ b, if V a b then 0 else r k a b) = _
  simp_rw [he]
  rw [← mass_sum]
  unfold r
  simp only [group_answers, mass_sum, mass_atom]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold bad
  cases V (f u) (g v) <;> simp

end

end MIPStar.GapFormal
