import Connes.Dinur.BridgeJoin.Predicate
import Connes.GapFormal.Laws

/-! Dinur/paper/costproduct.tex, maximum lengths. Simulate the player's
packed strategy by local coarse graining of its ordinary finite POVM. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur.BridgeJoin
open scoped Classical MatrixOrder
set_option maxHeartbeats 800000

variable {X Y U V A B C D ι κ : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Deterministic postprocessing of one POVM (sec:product). -/
def localPOVM (P : POVM C ι) (f : C → A) : POVM A ι where
  E := group P.E f
  posSemidef a := Matrix.nonneg_iff_posSemidef.mp
    (group_pos (fun c => (P.posSemidef c).nonneg) f a)
  sum_eq_one := (group_sum P.E f).trans P.sum_eq_one

/-- The old strategy can send its two encoded questions to the packed strategy, then decode the
answers independently (sec:product). -/
def simulate (S : QStrategy U V C D ι κ) (x : X → U) (y : Y → V)
    (f : X → C → A) (g : Y → D → B) : QStrategy X Y A B ι κ where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice i := localPOVM (S.alice (x i)) (f i)
  bob j := localPOVM (S.bob (y j)) (g j)

/-- The mass of a single atom restricted by a test (sec:product). -/
private lemma atom [DecidableEq A] [DecidableEq B] (u : A) (v : B) (p : ℝ)
    (t : A → B → Bool) :
    mass (fun a b => if u = a ∧ v = b then p else 0) t = if t u v then p else 0 := by
  simpa only [true_and, if_true, mul_ite, mul_one, mul_zero] using mass_atom True u v p t

/-- Push the event through both local readouts when evaluating the simulated play (sec:product). -/
theorem simulate_mass (S : QStrategy U V C D ι κ) (x : X → U) (y : Y → V)
    (f : X → C → A) (g : Y → D → B) (i : X) (j : Y) (t : A → B → Bool) :
    mass ((simulate S x y f g).corr i j) t =
      mass (S.corr (x i) (y j)) (fun c d => t (f i c) (g j d)) := by
  have h : (simulate S x y f g).corr i j = fun a b =>
      ∑ c, ∑ d, if f i c = a ∧ g j d = b then S.corr (x i) (y j) c d else 0 := by
    funext a b
    exact group_pair S.ψ (S.alice (x i)).E (S.bob (y j)).E (f i) (g j) a b
  rw [h]
  simp only [mass_sum, atom]
  rfl

/-- Every Boolean event has probability between zero and one (sec:product). -/
lemma event_bounds {p : Corr U V C D} (hp : Corr.IsProb p) (i : U) (j : V)
    (t : C → D → Bool) : mass (p i j) t ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun c _ => sum_nonneg fun d _ => by
      split <;> [exact hp.nonneg ..; exact le_rfl]
  · rw [← hp.sum_eq_one i j]
    exact sum_le_sum fun c _ => sum_le_sum fun d _ => by
      split <;> [exact le_rfl; exact hp.nonneg ..]

variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

/-- Pointwise simulation on every good pair. Overflow is charged exactly once per pair, with no
reference to which answers were produced (sec:product). -/
theorem simulate_bound (G : Game X Y A B) (x : X → U) (y : Y → V)
    (test : U → V → C → D → Bool) (f : X → C → A) (g : Y → D → B)
    (bad : X → Y → Prop)
    (same : ∀ i j, ¬bad i j → ∀ c d, test (x i) (y j) c d = G.V i j (f i c) (g j d))
    (S : QStrategy U V C D ι κ) :
    (mapped G x y test).winProb S.corr ≤ G.winProb (simulate S x y f g).corr +
      avg G (fun i j => if bad i j then 1 else 0) := by
  change avg (mapped G x y test) (fun u v => mass (S.corr u v) (test u v)) ≤
    avg G (fun i j => mass ((simulate S x y f g).corr i j) (G.V i j)) + _
  rw [mapped_avg, ← avg_add]
  apply avg_mono
  intro i j
  by_cases hb : bad i j
  · rw [if_pos hb]
    exact (event_bounds S.corr_isProb _ _ _).2.trans (le_add_of_nonneg_left
      (event_bounds (simulate S x y f g).corr_isProb i j _).1)
  · rw [if_neg hb, add_zero, simulate_mass, funext (fun c => funext (same i j hb c))]

#print axioms simulate_mass
#print axioms simulate_bound
end MIPStar.GapFormal.Signal
