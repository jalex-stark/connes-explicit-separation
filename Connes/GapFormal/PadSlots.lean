import Connes.GapFormal.PadChart

/-! costfirst.tex. Uniform ordered pairs in the padded incidence space. -/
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
open Grove Grove.Bill Grove.Raw HS Wire Real Channel Leakage
variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
local notation "Par" => (Draw.uniform F)
local notation "All" => (Draw.uniform (Point E))

namespace Chart
variable (c : Chart F E Z)
local notation "Domain" => ((V F × Z) × (V F × Z))

/-- Project the auxiliary line onto its physical coordinates (sec:intermediate). -/
def base (w : Domain) : Lines F := (w.1.1,w.2.1)

/-- Supply the padded slots and their pairwise uniform sampling law (sec:intermediate). -/
def slots (q : Fintype.card F = 2^18) : Slots c.geometry Domain F where
  atPt w t := c.linear.symm (run w t)
  prompt w t := c.ask (base w,t)
  size := q
  incidence := c.incidence
  single i g := (single i (fun x => g (c.linear.symm x))).trans
    (uniform_equiv c.linear.symm g)
  pair i j k g := by
    rw [Wide.pair k (fun x y => g (c.linear.symm x) (c.linear.symm y))]
    simp only [uniform_equiv c.linear.symm]
    exact uniform_equiv c.linear.symm (fun x => (All).E (g x))

/-- Recover a raw line and parameter from the encoded prompt (sec:intermediate). -/
def query (w : Line E) := Function.invFun c.ask w
/-- Embed a raw polynomial evaluation into the auxiliary scalar alphabet (sec:intermediate). -/
def coded (w : Lines F × F) (a : Answer F) : Word E := fun _ => c.send (readAt w.2 a)

variable (Q : Lines F → Projectors (Answer F) ι)

variable [DecidableEq E]
/-- Realize physical line measurements as instruments for the auxiliary geometry
(sec:intermediate). -/
def instruments : Instruments E ι where
  line w := HS.coarse (Q (c.query w).1) (c.coded (c.query w))
  batch _ := HS.coarse (Q (0,0)) (fun _ => 0)

omit [Field E] [Fintype Z] [AddCommGroup Z] [Module F Z] in
/-- At a valid prompt the two coarse grainings reduce to a single evaluation (sec:intermediate). -/
theorem asked (w : Lines F) (t : F) :
    (c.instruments Q).line (c.ask (w,t)) = HS.coarse (Q w) (c.coded (w,t)) := by
  have h : c.query (c.ask (w,t)) = (w,t) := Function.leftInverse_invFun c.ask.injective _
  simp only [instruments,h]


omit [Fintype Z] [AddCommGroup Z] [Module F Z] in
/-- Identify the observed scalar projectors with encoded evaluations (sec:intermediate). -/
theorem observed (x : Point E) (w : Lines F) (t : F) :
    (scan c.geometry (c.instruments Q)).P x (c.ask (w,t)) =
      HS.coarse (Q w) (fun a => c.send (readAt t a)) := by
  simp only [scan,asked,HS.grouped]
  rfl

#print axioms slots
#print axioms observed
end Chart
end MIPStar.GapFormal.ScalePrice.Wide
