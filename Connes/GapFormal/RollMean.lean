import Connes.GapFormal.RollTransfer

/-! costtranscript.tex. Average the physical comparisons on their common marginal. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))


open Connes.Dinur.Bridge
/-- Full transcript measurement indexed by challenge vector and hash key (sec:sums). -/
abbrev Full (F κ : Type) [Fintype F] [Fintype κ] [DecidableEq κ] :=
  Packet F → Projectors (Chain F) κ
/-- Polynomial report measurement indexed only by the stage and preceding challenges (sec:sums). -/
abbrev Prefix (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] :=
  (j : Step) → Past F j → Projectors (Report F) ι

open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
local notation "Pk" => (Draw.uniform (Packet F))
variable [DecidableEq ι] [DecidableEq κ] [Fintype G]
  (D : Full F κ) (C : Prefix F ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Average a transcript cost over the common challenge and key law (sec:sums). -/
def mean (w : Wide.V F → G → Chain F → ℝ) :=
  (Pk).E fun p => bill (D p) K Y (w p.1)

/-- The average of a nonnegative cost is nonnegative (sec:sums). -/
lemma mean_nn {w : Wide.V F → G → Chain F → ℝ} (h : ∀ z g a, 0 ≤ w z g a) :
    0 ≤ mean D K Y w := (Pk).nn fun _ => bill_nn _ _ _ (h _)

/-- Compare mean transcript costs by their weights (sec:sums). -/
lemma mean_le {u w : Wide.V F → G → Chain F → ℝ} (h : ∀ z g a, u z g a ≤ w z g a) :
    mean D K Y u ≤ mean D K Y w := (Pk).mono fun _ => bill_mono _ _ _ (h _)
namespace Rules
variable (s : Rules F G) (j : Step)

/-- Expected disagreement of the opened triple at a stage (sec:sums). -/
def mismatch := (Pk).E fun p => s.price j p.1 p.2 (D p) (C j (past j p.1)) Y
/-- Sequential correction cost using only the prefix measurement (sec:sums). -/
def caught (p : Packet F) := s.hits j p.1 p.2 (C j (past j p.1)) K Y
/-- Sequential incoming charge using only the prefix measurement (sec:sums). -/
def called (p : Packet F) := s.asks j p.1 p.2 (C j (past j p.1)) K Y

omit [DecidableEq κ] in
/-- Hide the key and resample the current challenge in the prefix comparison (sec:sums). -/
lemma hideKey (q : Fintype.card F = 2^18) :
    (Pk).E (s.caught C K Y j) ≤ (Pk).E (s.called C K Y j) := by
  rw [renew j,renew j]
  refine (Pts).mono fun z => ?_
  simp only [caught,called,past_update]
  exact s.hit j z (C j (past j z)) K Y q

omit [Fintype G] in
/-- The mean opened disagreement is nonnegative (sec:sums). -/
lemma mismatch_nn : 0 ≤ s.mismatch D C Y j :=
  (Pk).nn fun _ => s.price_nn _ _ _ _ _ _

/-- Transfer a single stage edge to its mean incoming charge and disagreement (sec:sums). -/
theorem per_stage (q : Fintype.card F = 2^18) :
    √(mean D K Y (s.winEdge j)) ≤
      √(mean D K Y (s.due j))+fee*√(s.mismatch D C Y j) :=
  transfer (Pk) (fun _ => s.price_nn _ _ _ _ _ _)
    (fun _ => bill_nn _ _ _ (s.due_nn _ _))
    (fun _ => s.hits_nn _ _ _ _ _ _) (fun _ => s.out _ _ _ _ _ _ _)
    (s.hideKey C K Y j q) (fun _ => s.two _ _ _ _ _ _ _)

#print axioms hideKey
#print axioms per_stage
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
