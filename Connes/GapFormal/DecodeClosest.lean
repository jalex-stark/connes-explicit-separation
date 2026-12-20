import Connes.GapFormal.DecodeFibre

/-! costrank.tex. Nearest legal report and agreement of a mixture. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Nontrivial B] (q : Draw ι) (φ : ι → B → A) (f : ι → A) (p : Draw B)


/-- Agreement of a fixed report with the desired values (sec:directions). -/
def agrees (b : B) := q.E fun i => if φ i b = f i then 1 else 0

/-- Select a legal report of greatest agreement (sec:directions). -/
def closest := champion (agrees q φ f)
/-- Best attainable agreement with the chosen values (sec:directions). -/
def best := agrees q φ f (closest q φ f)
/-- Mean probability that a sampled report gives the chosen value (sec:directions). -/
def home := q.E fun i => (p.map (φ i)).w (f i)

omit [Fintype A] in
/-- Agreement of any report is bounded by the best agreement (sec:directions). -/
lemma agrees_le (b : B) : agrees q φ f b ≤ best q φ f :=
  peak (agrees q φ f) b

omit [Fintype A] in
/-- Best agreement is at most one (sec:directions). -/
lemma best_cap : best q φ f ≤ 1 := by
  unfold best agrees
  refine le_trans (q.mono ?_) (q.const 1).le
  intro i
  split <;> norm_num

omit [Fintype A] in
/-- Best agreement is nonnegative (sec:directions). -/
lemma best_pos : 0 ≤ best q φ f := by
  unfold best agrees
  apply q.nn
  intro i
  split <;> norm_num

/-- Randomizing the report cannot improve best agreement (sec:directions). -/
lemma home_le : home q φ f p ≤ best q φ f := by
  simp only [home,← atom_mean,q.flip p]
  exact (p.mono (agrees_le q φ f)).trans (p.const _).le

/-- Largest probability of a report (sec:directions). -/
def top (p : Draw B) := p.w (champion p.w)
/-- Second largest probability of a report (sec:directions). -/
def second (p : Draw B) := p.w (runner p.w)

/-- The largest probability dominates the second (sec:directions). -/
lemma top_ge : second p ≤ top p := desc p.w (before B).le

/-- The second probability is at most one half (sec:directions). -/
lemma second_cap : second p ≤ 1/2 := by
  have k : top p + second p ≤ 1 := (pair_le p.w p.pos (ranked p.w)).trans p.total.le
  linarith only [top_ge p,k]

#print axioms home_le
#print axioms second_cap
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
