import Connes.GapFormal.HarmonicWrong

/-! costblock.tex. Conditional mismatch is a squared seminorm. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

open Real
variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)


/-- Mismatch against two conditionally independent measurements (sec:flow). -/
def localCost (U : Op ι) := p.E fun i => p.E fun j => HS.wrong (T i) (T j) U

/-- The local mismatch cost is nonnegative (sec:flow). -/
lemma local_nn (U : Op ι) : 0 ≤ localCost p T U :=
  p.nn fun _ => p.nn fun _ => wrong_nn _ _ _

/-- Root local mismatch changes by at most the input distance (sec:flow). -/
lemma local_move (U V : Op ι) :
    √(localCost p T V) ≤ √(localCost p T U) + √(sqF (U-V)) := by
  have r (i : A) := p.lift_add (fun j => wrong_move (T i) (T j) U V)
    (fun j => wrong_nn _ _ _) (fun _ => sqF_nn _)
  simp only [Draw.const] at r
  simpa only [Draw.const] using p.lift_add r (fun i => p.nn fun _ => wrong_nn _ _ _)
    (fun _ => sqF_nn _)

/-- The local mismatch cost is convex under averaging (sec:flow). -/
lemma local_mix (q : Draw B) (Z : B → Op ι) :
    localCost p T (mix q.w Z) ≤ q.E (fun i => localCost p T (Z i)) := by
  unfold localCost
  rw [Draw.flip q p]
  refine p.mono fun i => ?_
  rw [Draw.flip q p]
  exact p.mono fun j => wrong_mix (T i) (T j) q Z

/-- Compute local mismatch using the averaged point effects (sec:flow). -/
lemma local_trace {U : Op ι} (s : Uᴴ = U) :
    localCost p T U = sqF U - ∑ i, tr (U*(M₀).E i*U*(M₀).E i) := by
  simp only [localCost,wrong_trace _ _ _ s,Draw.sub,Draw.const,Draw.sum,Leakage.avg,
    ← m_left,← m_right,mixed_trace]
  apply congrArg (fun z => sqF U - z)
  refine sum_congr rfl fun i _ => ?_
  exact p.flip p (fun l r => tr (U*(T l).E i*U*(T r).E i))

#print axioms local_move
#print axioms local_mix
#print axioms local_trace
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
