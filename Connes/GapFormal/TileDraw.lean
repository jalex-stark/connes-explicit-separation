import Connes.GapFormal.RimDensity
import Connes.Dinur.BridgePath.Extension

/-! costpacked.tex. The private mask law and its nested expectations. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

variable (D : Design F V) (P : Pairing F V)

/-- Private data of one mask sample (sec:packed). -/
abbrev Tape (F V : Type) [Field F] := Index × Diag × Fˣ × V
/-- Product of the uniform index, position, unit and complement laws (sec:packed). -/
def law := (U Index).product ((U Diag).product ((U Fˣ).product (U V)))

omit [CharP F 2] [Module F V] in
/-- Expand the private law as four nested expectations (sec:packed). -/
lemma integrate (g : Tape F V → ℝ) :
    law.E g = (U Index).E (fun j => (U Diag).E fun i => (U Fˣ).E fun a =>
      (U V).E fun x => g (j,i,a,x)) := by
  simp only [law,Draw.product_E]

/-- Visible row label selected from a tape (sec:packed). -/
def t (z : Tape F V) := D.label z.1 z.2.1
/-- Argument for the selected plane (sec:packed). -/
def s (z : Tape F V) := D.point z.1 z.2.1 z.2.2.1.val z.2.2.2
/-- First plane mask computed from the tape (sec:packed). -/
def left (z : Tape F V) := (D.plane P (t D z)).u (s D z)
/-- Second plane mask computed from the tape (sec:packed). -/
def right (z : Tape F V) := (D.plane P (t D z)).w (s D z)

/-- Factor the joint mask average into its conditional and marginal laws (sec:packed). -/
lemma sample (g : V → V → ℝ) :
    law.E (fun z => g (left D P z) (right D P z)) =
    (U Index).E fun j => (U Fˣ).E fun a =>
      (D.left P j a).E (fun x => g x (D.w j a.val)) := by
  rw [integrate]
  refine Draw.cong _ fun j => ?_
  rw [Draw.flip]
  simp only [Design.left,Draw.bind_E,Draw.map_E,right,s,t,Design.plane,Design.label,
    point,Vectors.last]
  rfl

#print axioms sample
#print axioms integrate
end MIPStar.GapFormal.ScalePrice.Tile
