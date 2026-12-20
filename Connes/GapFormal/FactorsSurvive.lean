import Connes.GapFormal.FactorsCost

/-! PRODUCT_CODE.md §2. A single joint finite strategy on the product alphabet. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped Classical MatrixOrder
set_option maxHeartbeats 1600000

/-- Both players can act on all their inputs at once (PRODUCT_CODE.md §2). -/
abbrev Play (X Y A B : Fin n → Type) (ι κ : Type)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] :=
  QStrategy (∀ i, X i) (∀ i, Y i) (∀ i, A i) (∀ i, B i) ι κ

variable {ι κ : Type}
/-- Acceptance of all coordinates in T (PRODUCT_CODE.md §2). -/
def AllAt (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (T : Finset (Fin n)) (z : Sample X Y)
    (u : ∀ i, A i) (v : ∀ i, B i) : Prop :=
  ∀ i ∈ T, (G i).V (z i).1 (z i).2 (u i) (v i) = true

/-- Passing an enlarged set means passing the added coordinate and the old set (PRODUCT_CODE.md
§2). -/
lemma all_insert (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (T : Finset (Fin n)) (z : Sample X Y)
    (u : ∀ i, A i) (v : ∀ i, B i) (i : Fin n) :
    AllAt G (insert i T) z u v ↔
      (G i).V (z i).1 (z i).2 (u i) (v i) = true ∧ AllAt G T z u v := by
  simp only [AllAt, Finset.forall_mem_insert]

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (S : Play X Y A B ι κ)

/-- Probability of the tested comparison event, before conditioning (PRODUCT_CODE.md §2). -/
def survive (T : Finset (Fin n)) : ℝ :=
  expect G fun z => ∑ u, ∑ v, if AllAt G T z u v then
    S.corr (fun i => (z i).1) (fun i => (z i).2) u v else 0

/-- Every strategy passes the empty set under the normalized law (PRODUCT_CODE.md §2). -/
theorem survive_empty (ht : ∀ i, (G i).total ≠ 0) : survive G S ∅ = 1 := by
  simp only [survive, AllAt, notMem_empty, IsEmpty.forall_iff, implies_true, if_true,
    S.corr_isProb.sum_eq_one, expect_const G ht]

/-- Survival on the full set is the win probability of the product game (PRODUCT_CODE.md §2). -/
theorem survive_all : survive G S univ = (game G).winProb S.corr := by
  rw [survive, expect_split, Game.winProb]
  simp only [AllAt, Finset.mem_univ, forall_const, game, decide_eq_true_eq]

/-- Requiring more coordinates can only reduce the survival probability (PRODUCT_CODE.md §2). -/
theorem survive_mono : Antitone (survive G S) := by
  intro T U h
  apply expect_mono
  intro z
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases hu : AllAt G U z u v
  · have ht : AllAt G T z u v := fun j hj => hu j (h hj)
    rw [if_pos hu, if_pos ht]
  rw [if_neg hu]
  split
  · exact S.corr_isProb.nonneg _ _ _ _
  · exact le_rfl

#print axioms survive_empty
#print axioms survive_all
#print axioms survive_mono
end MIPStar.GapFormal.Independent
