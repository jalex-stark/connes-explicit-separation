import Connes.GapFormal.WideRecover
import Connes.GapFormal.ReportGrouping

/-! costfirst.tex. Padding is internal to the proof and does not enter the protocol. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Wide
open Grove Grove.Bill Grove.Raw HS Wire Real
variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
local notation "Par" => (Draw.uniform F)
local notation "All" => (Draw.uniform (Point E))


/-- Coordinates to apply the Scan comparison. Only the projection onto V is measured
(sec:intermediate). -/
structure Chart (F E Z : Type) where
  linear : Point E ≃ V F × Z
  ask : (Lines F × F) ↪ Line E
  send : F ↪ E

namespace Chart
variable (c : Chart F E Z)

/-- Project a padded point to its physical point (sec:intermediate). -/
def proj (x : Point E) := (c.linear x).1
/-- Encode a raw line through a specified point and the evaluation parameter (sec:intermediate). -/
def prompt (x : V F) (d : V F × F) := c.ask (through x d,d.2)
/-- Extend a raw label to the auxiliary point space (sec:intermediate). -/
def labels (a : Label F) (x : Point E) := c.send (a.val (c.proj x))

/-- Realize the raw sampling law in the padded geometry (sec:intermediate). -/
def geometry : Geometry E where
  lines x := (Dirs).map (c.prompt (c.proj x))
  batches := Draw.uniform _
  atSlot _ _ := 0
  scalar _ a := a 0
  compress _ _ _ := 0

omit [Module F Z] in
/-- Projection of a uniform padded point is uniform (sec:intermediate). -/
lemma proj_avg (f : V F → ℝ) : (All).E (fun x => f (c.proj x)) = (Pts).E f := by
  refine (uniform_equiv c.linear (fun x => f x.1)).trans ?_
  rw [uniform_prod]
  simp only [Draw.const]

omit [Module F Z] in
/-- Discard the unused components of the padded direction average (sec:intermediate). -/
lemma dir_avg (g : V F × F → ℝ) :
    (Draw.uniform ((V F × Z) × F)).E (fun d => g (d.1.1,d.2)) = (Dirs).E g := by
  simp only [uniform_prod,Draw.const]

/-- Express padded incidence by raw parameter sampling (sec:intermediate). -/
lemma incidence (g : Point E → Line E → ℝ) :
    (All).E (fun x => (c.geometry.lines x).E (g x)) =
    (Draw.uniform ((V F × Z) × (V F × Z))).E (fun w => (Par).E
      fun i => g (c.linear.symm (run w i)) (c.ask ((w.1.1,w.2.1),i))) := by
  rw [← uniform_equiv c.linear.symm]
  have k := incident (fun x w t => g (c.linear.symm x) (c.ask ((w.1.1,w.2.1),t)))
  refine Eq.trans ?_ k
  refine Draw.cong _ fun x => ?_
  simp only [geometry,Draw.map_E,proj,Equiv.apply_symm_apply]
  exact (dir_avg (Z:=Z) (fun d => g (c.linear.symm x) (c.prompt x.1 d))).symm

#print axioms proj_avg
#print axioms incidence
end Chart
end MIPStar.GapFormal.ScalePrice.Wide
