import Connes.GapFormal.BookChecks

/-! Dinur/paper/costdecode.tex. Local scalar tasks on arbitrary
unnormalized vectors, independent of all addresses and the full test. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Wire
variable {X Y F L ι κ : Type} [Fintype F] [Nonempty F] [DecidableEq F]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype L]
open Real

/-- The data visible in P and J, independent of the old game (sec:label). -/
structure Geometry (F : Type) [Fintype F] where
  lines : Point F → Draw (Line F)
  batches : Draw (Batch F)
  atSlot : Batch F → Fin 12 → Point F
  scalar : Point F → Word F → F
  compress : Batch F → Fin 12 → F → Seven

/-- Forget the address and transcript data, retaining only local incidence and readout
(sec:label). -/
def Protocol.geometry (e : Protocol X Y F) : Geometry F :=
  ⟨e.lines,e.batches,e.atSlot,e.scalar,e.compress⟩

/-- The line and batch measurements of a single player (sec:label). -/
structure Instruments (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] where
  line : Line F → Projectors (Word F) ι
  batch : Batch F → Projectors Digest ι

namespace Geometry
variable (e : Geometry F) (A : Instruments F ι) (B : Instruments F κ)
  (s : L → Bool) (p : L → Point F → F) (M : POVM L ι) (N : POVM L κ) (u : ι × κ → ℂ)

/-- Probability mass of unequal line evaluations at a common point (sec:label). -/
def rawP := (Draw.uniform (Point F)).E fun z => (e.lines z).E fun w => (e.lines z).E fun v =>
  event u (A.line w) (B.line v) (fun a b => decide (e.scalar z a ≠ e.scalar z b))

/-- A batch entry disagrees with the compressed value of the line at its slot (sec:label). -/
def bad (b : Batch F) (i : Fin 12) (a : Word F) (d : Digest) :=
  decide (e.compress b i (e.scalar (e.atSlot b i) a) ≠ d i)

/-- Mean disagreement of the line and batch reports over both orientations (sec:label). -/
def rawJ := (e.batches.product (Draw.uniform (Fin 12))).E fun z =>
  (e.lines (e.atSlot z.1 z.2)).E fun w =>
    (event u (A.line w) (B.batch z.1) (e.bad z.1 z.2)+
     event u (A.batch z.1) (B.line w) (fun a b => e.bad z.1 z.2 b a))/2

/-- Successful left decoder disagreement with a sampled line (sec:label). -/
def predictL (z : Point F) (w : Line F) := ∑ i, ∑ j,
  if Stack.disagree s (fun _ => true) (fun l => p l z) (e.scalar z) i j then
    pair u (M.E i) ((B.line w).E j) else 0

/-- Successful right decoder disagreement with a sampled line (sec:label). -/
def predictR (z : Point F) (w : Line F) := ∑ i, ∑ j,
  if Stack.disagree (fun _ => true) s (e.scalar z) (fun l => p l z) i j then
    pair u ((A.line w).E i) (N.E j) else 0

/-- Average successful decoder error against a line at a uniform point (sec:label). -/
def rawL := (Draw.uniform (Point F)).E fun z => (e.lines z).E fun w =>
  (e.predictR A s p N u z w+e.predictL B s p M u z w)/2

/-- Simultaneous failure and cutoff inequalities on every vector for the same pair of POVMs
(sec:label). -/
structure Bound : Prop where
  loss : ∀ v, Enlarge.fail M N s v ≤ W.wp*e.rawP A B v + W.wj*e.rawJ A B v
  cutoff : ∀ v, (1-W.cutoff)*√(e.rawL A B s p M N v) ≤
    √2*W.lineCut*√(e.rawP A B v)+W.cutoff*√(Enlarge.fail M N s v)

/-- One choice of POVMs for all vectors. No measurement on the full or prefix player is an input
to this task (sec:label). -/
def Decodes : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Instruments F ι) (B : Instruments F κ), ∃ M N, e.Bound A B s p M N

end Geometry
end Wire
#print axioms Wire.Geometry.Bound
#print axioms Wire.Geometry.Decodes
end MIPStar.GapFormal.ScalePrice
