import Connes.GapFormal.GroveDesign

/-! Dinur/paper/costdecode.tex, realization of the conditional
line arrays by the measurement on the second player. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)


open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Design
variable (a : A)

/-- Realize the conditional parameter tests using the opposite line measurement (sec:label). -/
def screen (ι : Type) [Fintype ι] [DecidableEq ι] (d : Design c e f)
    (N : Instruments F κ) (a : A) : Cloud F (Word F) (ι × κ) where
  gate w := {
    p := (Par)
    Q := (Actor.right ι).pvm (N.line w)
    hit t b := decide (e.scalar (point c w t) b = f a (point c w t))
    few := d.rare a w }
  uniform _ := rfl

omit [Fintype A] in
/-- The sampled test equals the lifted point readout on the given line (sec:label). -/
lemma single (w : Line F) (t : F) :
    ((d.screen ι N a).gate w).test t =
      (BR).op (((scan e N).P (point c w t) w).E (f a (point c w t))) := by
  simp only [screen,Gate.test,BridgeWalsh.select,Actor.pvm,scan,HS.coarse,
    BridgeHybrid.group,BridgeHybrid.part,map_sum,decide_eq_true_eq]
  exact sum_congr rfl fun b _ => by split <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- Exchange uniform line and parameter sampling for point and incident line sampling
(sec:label). -/
lemma across (c : Chart F) (G : Point F → Line F → Op ι) :
    mix (Lns).w (fun w => mix (Par).w fun t => G (point c w t) w) =
    mix (Pts).w (fun z => mix (through c z).w (G z)) := by
  ext i j
  apply Complex.ext
  · simp only [m_re]; exact (through_E c fun z w => (G z w i j).re).symm
  · simp only [m_im]; exact (through_E c fun z w => (G z w i j).im).symm

omit [Fintype A] in
/-- Averaging the line matches gives the opposite prediction effect (sec:label). -/
lemma screen_mean :
    mix (Lns).w (fun w => ((d.screen ι N a).gate w).M) =
    (BR).op (prediction (scan e N) f a) := by
  change mix (Lns).w (fun w => mix (Par).w (fun t => ((d.screen ι N a).gate w).test t)) = _
  simp only [single,Actor.mix_op]
  rw [across c (G:=fun x w => ((scan e N).P x w).E (f a x))]
  simp only [prediction,scan,d.lines]
  rfl

omit [Fintype A] in
/-- The overall response is the opposite prediction applied to the vector (sec:label). -/
lemma response_mean :
    (d.screen ι N a).overall v = (BR).op (prediction (scan e N) f a) *ᵥ v := by
  rw [← screen_mean d N a,apply_mix]
  rfl

omit [Fintype A] in
/-- The line mismatch cost is the pairing with opposite prediction failure (sec:label). -/
lemma screen_cost :
    (d.screen ι N a).cost v = pair v 1 (missLabel (scan e N) f a) := by
  have g := m_ip (Lns) (fun w => ((d.screen ι N a).gate w).J) v v
  rw [show (d.screen ι N a).cost v = _ from g.symm]
  simp only [Gate.J,m_sub,m_const,screen_mean,missLabel]
  change _ = ip v ((BR).op (1 - prediction (scan e N) f a) *ᵥ v)
  rw [map_sub,map_one]

end Design
#print axioms Design.single
#print axioms Design.response_mean
#print axioms Design.screen_cost
end Grove
end MIPStar.GapFormal.ScalePrice
