import Connes.GapFormal.DecodePairMoment

/-! costrank.tex and costdirections.tex. Orientations of a uniform incidence. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)


/-- Identity chart for the scalar decoding argument (sec:directions). -/
def chartId (F : Type) [Field F] : Chart F := LinearEquiv.refl F (Point F)

/-- Express a uniform point and direction by a uniform line and parameter (sec:directions). -/
lemma incident (g : Point F → Line F → ℝ) :
    (Pts).E (fun x => (Par).E fun s => g x (name x s)) =
      (Lns).E fun w => (Par).E fun t => g (run w t) w := by
  have k := through_E (chartId F) g
  simp only [through,Draw.map_E] at k
  exact k

/-- Rotate a point and direction average into a line and parameter average (sec:directions). -/
lemma rotate (g : Line F → F → ℝ) :
    (Pts).E (fun x => (Par).E fun s => g (name x s) (x 0)) =
      (Lns).E fun w => (Par).E (g w) := by
  simpa only [param] using incident (fun x w => g w (x 0))

/-- Uniform line evaluation gives a uniform point (sec:directions). -/
lemma on_point (g : Point F → ℝ) :
    (Lns).E (fun w => (Par).E fun t => g (run w t)) = (Pts).E g := by
  simpa only [Draw.const] using (incident (fun x (_ : Line F) => g x)).symm

/-- Average a function over lines through one point (sec:directions). -/
def across (g : Line F → ℝ) (x : Point F) := (Par).E fun s => g (name x s)

/-- Averaging incident line means gives the uniform line mean (sec:directions). -/
lemma across_mean (g : Line F → ℝ) : (Pts).E (across g) = (Lns).E g := by
  simpa only [across,Draw.const] using incident (fun _ w => g w)

/-- Control variation of incident averages by the line variance (sec:directions). -/
theorem across_var [CharP F 2] (q : Fintype.card F = 2^18) (g : Line F → ℝ) :
    Moving.variance (Pts) (across g) ≤ W.s₀*Moving.variance (Lns) g := by
  have e : across g = atPoint (chartId F) g := by
    funext x
    unfold atPoint through
    rw [Draw.map_E]
    rfl
  rw [e]
  exact line_bound _ q _

#print axioms rotate
#print axioms across_var
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
