import Connes.GapFormal.ArcInspect

/-! costfirst.tex. The line bridge at a single unpadded point. -/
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

/-- Physical line answer measurements indexed by raw affine lines (sec:intermediate). -/
abbrev Line (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] :=
  Lines F → Projectors (Answer F) ι
/-- A direction and evaluation parameter for a line through the tested point (sec:intermediate). -/
abbrev Bearing (F : Type) := V F × F
/-- Read the terminal claim from a transcript (sec:intermediate). -/
def last (a : Chain F) := a.1 (Fin.last 153)

variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι)
  (M : Line F ι) (N : Line F κ) (D : Full F κ) (h : V F → F → F)

/-- Compare a successful label to the opposite line evaluation (sec:intermediate). -/
def see (x : V F) (e : Bearing F) :=
  err u P (N (through x e)) Option.isSome ok (fun l => read l x) (readAt e.2)
/-- Compare two line evaluations at the shared point (sec:intermediate). -/
def hit (x : V F) (d e : Bearing F) :=
  err u (M (through x d)) (N (through x e)) ok ok (readAt d.2) (readAt e.2)
/-- Compare the payload computed from a line answer to the last claim (sec:intermediate). -/
def meet (p : Packet F) (d : Bearing F) :=
  err u (M (through p.1 d)) (D p) ok ok (fun a => h p.1 (readAt d.2 a)) last
/-- Compare the decoded payload directly to the last claim (sec:intermediate). -/
def atEnd (p : Packet F) :=
  err u P (D p) Option.isSome ok (fun l => h p.1 (read l p.1)) last

/-- Connect the endpoint measurements via two line comparisons at one point (sec:intermediate). -/
theorem single (p : Packet F) (d e : Bearing F) :
    √(atEnd u P D h p) ≤ √(see u P N p.1 e)+√(hit u M N p.1 d e)+√(meet u M D h p d) := by
  have a := three u P (D p) (M (through p.1 d)) (N (through p.1 e)) Option.isSome ok
    (fun l => h p.1 (read l p.1)) last (fun b => h p.1 (readAt d.2 b))
    (fun b => h p.1 (readAt e.2 b))
  refine a.trans (add_le_add_left (add_le_add (sqrt_le_sqrt ?_) (sqrt_le_sqrt ?_)) _)
  · exact post u P _ _ _ (fun l => read l p.1) (readAt e.2) (h p.1)
  · exact post u _ _ _ _ (readAt d.2) (readAt e.2) (h p.1)

#print axioms single
end MIPStar.GapFormal.ScalePrice.First.Arc
