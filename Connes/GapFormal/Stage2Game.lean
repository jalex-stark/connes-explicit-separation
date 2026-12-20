import Connes.GapFormal.Stage2Exception

/-! costpacked.tex. Uniform game after applying the storage cap. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Second
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin Finset
open Signal (Draw)
open Incidence (Pairing Plane Design Label)
open Sampler (Plan)
open Tableau (Role Alice Bob AKey BKey countA countB)
open StagePlay (face Answer)
open Power (Address Site Projection Letters)
open scoped Classical Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {K : Type} [Field K] [Fintype K]
variable (h : Names K)
variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)

open StagePlay (Law Reads)
local notation "S₀" => (StagePlay.free G p L R f g)

/-- Require Alice's total address cost to fit the budget (sec:packed). -/
def fitsA (x : X K) := (∑ t, east (a h x t)) ≤ budget
/-- Require Bob's total address cost to fit the budget (sec:packed). -/
def fitsB (y : Y K) := (∑ t, west (b h y t)) ≤ budget

/-- Apply the first storage tail estimate (sec:packed). -/
lemma excessA : (U (X K)).E (fun x => excess (fitsA h x)) ≤ tail (14457564/1024) :=
  cheb (lawA h) (sizeP h) east east_mean (by constructor <;> norm_num) (fun i => capped i.1)

/-- Apply the second storage tail estimate (sec:packed). -/
lemma excessB : (U (Y K)).E (fun y => excess (fitsB h y)) ≤ tail (3574024/256) :=
  cheb (lawB h) (sizeP h) west west_mean (by constructor <;> norm_num) (fun j => capped j.1)

/-- The game to be represented by two records and seven rows (sec:packed). -/
def packed := allow (full h G p L R f g) (fitsA h) (fitsB h)

omit [Fintype Q] [Fintype I] [Fintype C] in
/-- The exception rule preserves the independent uniform question law (sec:packed). -/
lemma free : Power.Free (packed h G p L R f g) := Power.uniform _

omit [Fintype Q] [Fintype I] [Fintype C] in
/-- Total question mass remains one (sec:packed). -/
lemma total : (packed h G p L R f g).total = 1 := by
  change (full h G p L R f g).total = 1
  unfold full Power.powered Power.game
  rw [free_total]

variable (old : Game Q Q I I)

/-- The capped second power retains a finite-dimensional gap of at least 0.975 (sec:packed). -/
theorem gap [Nonempty Q] [Nonempty I] [DecidableEq K]
    (law : Law L R old) (test : Reads L R f g old)
    (ht : old.total ≠ 0) (hq : old.qValue ≤ 1-20986/100000) :
    (packed h G p L R f g).qValue ≤ 1-975/1000 := by
  refine cost_le _ _ _ (Power.uniform _) (by norm_num) ?_
  refine (add_le_add (add_le_add (finite h G p L R f g old law test ht hq)
    (excessA h)) (excessB h)).trans ?_
  linarith only [joint_tail]

#print axioms free
#print axioms total
#print axioms gap
end MIPStar.GapFormal.ScalePrice.Second
