import Connes.GapFormal.ArcOld

/-! costfirst.tex. Measurements at the visible prompts and the four ideal one-slot costs. -/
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

/-- Family of physical measurements for line, full and prefix prompts (sec:intermediate). -/
structure View (F ι : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] where
  line : Bool → Addr F → Line F ι
  full : Bool → First.Pair F → First.Weight F → Full F ι
  pref : Bool → First.Pair F → First.Weight F → Prefix F ι

/-- Decoded label measurements indexed by role and address (sec:intermediate). -/
abbrev Guess (F ι : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] :=
  Bool → Addr F → Projectors (Outcome F) ι

/-- Select the old address for one of the two roles (sec:intermediate). -/
def key (d : Bool) (p : First.Pair F) := if d then p.2 else p.1
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- Point disagreement of the line measurements at a selected address (sec:intermediate). -/
def lines (d : Bool) := Wide.clash u (M.line d (key d p)) (N.line d (key d p))
/-- Alignment error between the line payload and full transcript (sec:intermediate). -/
def anchor (d : Bool) :=
  align u (M.line d (key d p)) (N.full d p w) (payload r e c d p w)
/-- Opening error against a prefix polynomial (sec:intermediate). -/
def prefixCost (d : Bool) := opened u (M.pref d p w) (N.full d p w) r.sym
/-- Initial discrepancy between the two transcript measurements (sec:intermediate). -/
def startCost := cross u (M.full true p w) (N.full false p w)

/-- Prediction error between a decoded label and an opposite line (sec:intermediate). -/
def inferred (d : Bool) := predict u (P d (key d p)) (N.line d (key d p))
/-- Failure of the selected decoder measurement (sec:intermediate). -/
def failureCost (d : Bool) := miss u (P d (key d p))

/-- One-sided cost including decoder failure and the transcript comparisons (sec:intermediate). -/
def partialCost (d : Bool) :=
  failureCost u P p d+7*inferred u N P p d+11*lines u M N p d+
    21*anchor u M N r e c p w d+656*prefixCost u M N r p w d

/-- Combine the two partial costs and the initial comparison (sec:intermediate). -/
def firstCharge :=
  partialCost u M N P r e c p w false+
    partialCost (reverse u) N M Q r e c p w true+100*startCost u M N p w

#print axioms firstCharge
end MIPStar.GapFormal.ScalePrice.First.Arc
