import Connes.GapFormal.RollForget

/-! costtranscript.tex. Fixed-vector costs at one exposed transcript. -/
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

open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
namespace Rules
variable (s : Rules F G) (j : Step) (z : Wide.V F) (k : Report F)
  (D : Projectors (Chain F) κ) (C : Projectors (Report F) ι)
  (K : Projectors G ι) (Y : Matrix κ ι ℂ)
local notation "D₃" => (HS.coarse D (triple j))
local notation "C₃" => (HS.coarse C (supply s.alphabet (z j) k))
local notation "D₂" => (HS.coarse D (fun a => Prod.fst (triple j a)))
local notation "C₂" => (HS.coarse C (readPair s.alphabet (z j)))

/-- Indicator of a correcting edge for the observed adjacent claims (sec:sums). -/
def winEdge (g : G) (a : Chain F) := tag (s.edge g j z (triple j a).1)
/-- Incoming correction charge including the collision allowance (sec:sums). -/
def due (g : G) (a : Chain F) := (s.rate g j+chi)*tag (s.ask g j z (triple j a).1)
/-- Disagreement between the two measurements of the full triple (sec:sums). -/
def price := wrong D₃ C₃ Y
/-- Sequential cost of a correcting edge (sec:sums). -/
def hits := seqCost C₃ K Y (fun g a => tag (s.edge g j z a.1))
/-- Combined sequential charges for the hashed triple and the plain pair (sec:sums). -/
def asks := seqCost C₃ K Y (fun g a => s.rate g j*tag (s.ask g j z a.1)) +
  seqCost C₂ K Y (fun g a => chi*tag (s.ask g j z a))

/-- The hash collision allowance is nonnegative (sec:sums). -/
lemma chi_nn : 0 ≤ chi := by norm_num [chi]
omit [Fintype G] in
/-- The incoming correction charge is nonnegative (sec:sums). -/
lemma due_nn (g : G) (a : Chain F) : 0 ≤ s.due j z g a :=
  mul_nonneg (add_nonneg (s.rate_pos g j) chi_nn) (tag_nn _)
omit [Fintype G] in
/-- The comparison disagreement is nonnegative (sec:sums). -/
lemma price_nn : 0 ≤ s.price j z k D C Y := wrong_nn _ _ _
omit [DecidableEq κ] in
/-- The sequential edge cost is nonnegative (sec:sums). -/
lemma hits_nn : 0 ≤ s.hits j z k C K Y := seq_nn _ _ _ fun _ _ => tag_nn _
omit [DecidableEq κ] in
/-- The two sequential charges are nonnegative (sec:sums). -/
lemma asks_nn : 0 ≤ s.asks j z k C K Y :=
  add_nonneg (seq_nn _ _ _ fun _ _ => mul_nonneg (s.rate_pos _ _) (tag_nn _))
    (seq_nn _ _ _ fun _ _ => mul_nonneg chi_nn (tag_nn _))

/-- Transfer edge cost from the transcript to the sequential comparison (sec:sums). -/
theorem out :
    √(bill D K Y (s.winEdge j z)) ≤ √(s.hits j z k C K Y)+√(s.price j z k D C Y) := by
  have h := front D₃ C₃ K Y (fun g a => s.edge g j z a.1)
  rw [bill_coarse] at h
  exact h

#print axioms out
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
