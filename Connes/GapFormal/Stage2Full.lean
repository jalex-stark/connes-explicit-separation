import Connes.GapFormal.Stage2Positions

/-! costpacked.tex. All positions, before the space exceptions. -/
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

/-- Supply a packed-game answer for every evaluation position (sec:packed). -/
abbrev Claims (Q V I K : Type) := Point K → Answer Q V I

/-- Answers are functions on the whole second address grid (sec:packed). -/
def full : Game (X K) (Y K) (Claims Q V I K) (Claims Q V I K) :=
  Power.powered h.a h.b (Fin 2) S₀

variable (old : Game Q Q I I)

omit [Fintype I] [Fintype C] in
/-- The second quadratic power preserves the commuting witness (sec:packed). -/
lemma perfect (hl : Bell.Blocks L) (hr : Bell.Blocks R)
    (test : Reads L R f g old) (m : Mirrors old.V) : Mirrors (full h G p L R f g).V :=
  Power.mirrored S₀ (StagePlay.honest G p L R f g old hl hr test m) (a h) (b h)

/-- The finite value before allowing storage exceptions is at most 0.02373 (sec:packed). -/
theorem finite [Nonempty Q] [Nonempty I] [DecidableEq K]
    (law : Law L R old) (test : Reads L R f g old)
    (ht : old.total ≠ 0) (hq : old.qValue ≤ 1-20986/100000) :
    (full h G p L R f g).qValue ≤ 2373/100000 := by
  refine Power.second_packed h.a h.b (G:=S₀) h.size
    (Tableau.free _ _ _ _) (Tableau.comparison _ _ _ _) ?_
    (StagePlay.finite G p L R f g old law test ht hq (by norm_num))
  rw [StagePlay.free,Tableau.total]
  norm_num

#print axioms perfect
#print axioms finite
end MIPStar.GapFormal.ScalePrice.Second
