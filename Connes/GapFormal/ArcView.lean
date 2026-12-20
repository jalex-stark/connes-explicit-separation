import Connes.GapFormal.ArcExtend

/-! costfirst.tex. Extend every measurement on the same fixed inclusion. -/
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
open Enlarge
variable (l : Dilation (Outcome F) ι ι) (r' : Dilation (Outcome F) κ κ)
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- Extend all prompt measurements along one common inclusion (sec:intermediate). -/
def View.grow : View F (Fin l.n) where
  line d x z := Arc.grow l (M.line d x z)
  full d p w z := Arc.grow l (M.full d p w z)
  pref d p w j z := Arc.grow l (M.pref d p w j z)

/-- Extend each line measurement on a fixed larger space (sec:intermediate). -/
abbrev wideLine (R : Line F ι) : Line F (Fin l.n) := fun z => grow l (R z)

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- The raw line discrepancy is invariant under enlargement (sec:intermediate). -/
lemma clash_grow (R : Line F ι) (S : Line F κ) :
    Wide.clash (Enlarge.vec l r' u) (wideLine l R) (wideLine r' S) = Wide.clash u R S := by
  simp only [Wide.clash,wideLine,same_event]

/-- Each oriented pilot cost is invariant under enlargement (sec:intermediate). -/
lemma ordered_grow :
    ordered (Enlarge.vec l r' u) (M.grow l) (N.grow r') r e c p w =
    ordered u M N r e c p w := by
  simp only [ordered,portion,lines,anchor,prefixCost,startCost,align,opened,
    cross,Wide.clash,View.grow,same_err,same_event]
  unfold meet
  simp only [same_err]

/-- The mean ideal cost is unchanged on the enlarged spaces (sec:intermediate). -/
lemma ideal_grow :
    ideal (Enlarge.vec l r' u) (M.grow l) (N.grow r') r e c =
    ideal u M N r e c := by
  simp only [ideal,reverse_vec,ordered_grow]

#print axioms ideal_grow
end MIPStar.GapFormal.ScalePrice.First.Arc
