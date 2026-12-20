import Connes.GapFormal.ArcPrices

/-! costfirst.tex. The one-sided first claim for the actual payload and address. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι)
  (M : Line F ι) (N : Line F κ) (D : Full F κ) (h : V F → F → F)

/-- Read the initial claim from a transcript (sec:intermediate). -/
def init (a : Chain F) := a.1 0
/-- Compare a successful label's target value with the initial claim (sec:intermediate). -/
def start (t : Outcome F → F) := (Pk).E fun z => err u P (D z) Option.isSome ok t init

/-- The initial comparison error is nonnegative (sec:intermediate). -/
lemma start_nn (t : Outcome F → F) : 0 ≤ start u P D t :=
  Draw.nn _ fun _ => err_nn ..

variable (C : Prefix F ι)
/-- Weighted price of prediction, point, alignment and opening errors (sec:intermediate). -/
def ledger (E : Fin 4 ↪ F) :=
  7*predict u P N+11*Wide.clash u M N+21*align u M D h+656*opened u C D E
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- Actual grid sum associated with one decoded label and address pair (sec:intermediate). -/
def target (d : Bool) (l : Outcome F) := First.total r e c d p l w

/-- Charge the initial claim comparison on one side to the physical test prices
(sec:intermediate). -/
theorem on_side (q : Fintype.card F = 2^18) (d : Bool) :
    41/20*start u P D (target r e c p w d) ≤
    ledger u P M N D (payload r e c d p w) C r.sym := by
  have k := inspect u P C D (rules r e c d p w q) q
  have i (z : V F) : (rules r e c d p w q).y z 0 = target r e c p w d := by
    funext l
    simp only [rules,truth,target,Stage.initial,First.total]
    exact sum_congr rfl fun x _ => congrArg (polyH r e c d p w l)
      (show Stage.grid r.sym x = First.grid r x by funext i; rfl)
  have a (z : V F) : (rules r e c d p w q).y z (Fin.last 153) =
      fun l => payload r e c d p w z (read l z) := by
    funext l
    simp only [rules,truth,Stage.terminal,polyH]
  simp only [claim,i,a] at k
  exact one_tariff (predict_nn u P N) (clash_nn u M N)
    (align_nn u M D (payload r e c d p w)) (finish u P M N D (payload r e c d p w)) k

#print axioms on_side
end MIPStar.GapFormal.ScalePrice.First.Arc
