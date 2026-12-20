import Connes.GapFormal.LastMirrors
import Connes.GapFormal.ClosedMirrors

/-! Dinur/paper/segment.tex and schedules.tex. Compose the finite and commuting
reductions for an entire closed or terminal power. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.BridgePath Affine
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m K n b h j r t : ℕ} [NeZero K] {v w : ℝ}

/-- A full closed square followed by all-position affine inspection. No unverified hypotheses on
measurements or decoded strategies remain (sec:segment). -/
theorem Stage.closed (input : Stage m v) (hu : v < 1) (hw : 0 ≤ w)
    (W : Family (m+m) K n) (hn : 0 < n) (L : Layout Unit K b h j r t 2)
    (cap : let z := (Rates.bits b b h j r 2 t 2).closedPrice (bias K n)
           z^2 / (1-v+z^2) ≤ w) :
    Stage b w := by
  obtain ⟨U,V,_,_,_,_,old,⟨C,_,f,g,cmp⟩,hm,hq⟩ := input
  obtain ⟨D,_,_,_,⟨P⟩⟩ := reader_exists (U:=U) (V:=V)
  have mir := Square.closed_mirrors W P f g old cmp hm
  refine side_stage L.rows L.cols (closedTrial P f g W) hw mir (fun _ _ _ _ => rfl) ?_
  intro s hs
  exact (closed_prices (b:=b) (h:=h) (j:=j) (r:=r) (t:=t)
    P f g W old hn cmp hq hu s hs).trans cap

/-- The three-role final verifier, including all four extra predicates (sec:segment). -/
theorem Stage.terminal (input : Stage m v) (hv : 0 ≤ v) (hu : v ≤ 0.000317)
    (W : Family m K n) (hn : 0 < n) (L : Layout Empty K b h j r t 1)
    (cap : (Rates.bits b b h j r 2 t 1).endPrice (bias K n) v ≤ 0.964607) :
    Bound b 0.495 := by
  obtain ⟨U,V,_,_,_,_,old,_,hm,hq⟩ := input
  exact side_finish L.rows L.cols (terminalTrial old W) (by norm_num)
    (Square.last_mirrors W old hm) (terminal_prices old W hn hq hv hu cap)

#print axioms Stage.closed
#print axioms Stage.terminal
end MIPStar.GapFormal
