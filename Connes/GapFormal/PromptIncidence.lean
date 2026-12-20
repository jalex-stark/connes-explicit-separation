import Connes.GapFormal.PromptRamp

/-! costenergy.tex eq:varD and costscaleprice.tex. Apply the fixed
prompt calculation to the actual coarsened line projectors. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Prompt
open Block
open Ramp
variable [DecidableEq F] [DecidableEq ι] (e : Geometry F) (M : Instruments F ι)
local notation "S₁" => (scan e M)

/-- Require each pair of report readings to coincide rarely or identically on a line (eq:varD). -/
def Rare := ∀ w : Line F, HS.Collision (Par)
  (fun t => e.scalar (point c w t)) Grove.h

variable (l : e.lines = through c) (r : Rare c e)
include l r

/-- Control the integrated line variance by the collision rate times energy (eq:varD). -/
lemma line_energy {H : Op ι} (a : 0 ≤ H) (Q : Grid) (k : Fits Q (Ramp.spectra S₁ a)) :
    Q.normInt (fun u => lineLoss c (readings S₁ a u)) ≤ Grove.h * energy S₁ H := by
  rw [energy_off S₁ a.posSemidef.isHermitian.eq]
  have j : (S₁).lines = through c := l
  rw [j,through_E c (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale]
  unfold lineLoss
  rw [Grid.norm_draw]
  apply (Lns).mono
  intro w
  let f t := e.scalar (point c w t)
  exact cut_bound (M.line w) (Par) f H a Q (r w) fun i j =>
    paired_scan S₁ a k (point c w i) w (point c w j) w

variable [CharP F 2]

/-- Obtain the joint estimate for line readouts with the collision dichotomy (eq:varD). -/
theorem joint (q : Fintype.card F = 2^18) : Joint S₁ :=
  from_motion _ (from_line c S₁ l q (fun a Q k => line_energy c e M l r a Q k))

#print axioms joint
end Prompt
end Grove
end MIPStar.GapFormal.ScalePrice
