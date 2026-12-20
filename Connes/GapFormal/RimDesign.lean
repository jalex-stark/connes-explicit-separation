import Connes.GapFormal.RimLaw

/-! costpacked.tex. The two changes of measure on the actual hidden sampler. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]

/-- The data of a 296-label design (sec:packed). -/
structure Design (F V : Type) [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] where
  chart : Chart
  rows : Vectors F V chart
  d : Diag → F
  balance : Balanced d
  q : Fintype.card F = 2^18

namespace Design

/-- Construct incidence data, vectors and a balanced diagonal simultaneously (sec:packed). -/
theorem available (q : Fintype.card F = 2^18) (m : Fintype.card V = Fintype.card F^176947200) :
    Nonempty (Design F V) := by
  obtain ⟨C⟩ := Incidence.available
  obtain ⟨W⟩ := choose_vectors q m C
  obtain ⟨d,h⟩ := balanced q
  exact ⟨C,W,d,h,q⟩

variable (D : Design F V) (P : Pairing F V)

/-- The plane family associated to the chosen design (sec:packed). -/
def plane := D.rows.plane P D.d
/-- Plane argument map of the design (sec:packed). -/
def point := D.rows.argument
/-- Visible label assigned by the design (sec:packed). -/
def label := D.chart.slot
/-- First coordinate associated to a sampled design argument (sec:packed). -/
def u := D.rows.first P D.d
/-- Scaled vector forming the second coordinate (sec:packed). -/
def w (j : Index) (a : F) := a • D.rows.w j

/-- First mask law conditional on an index and nonzero scalar (sec:packed). -/
def left (j : Index) (a : Fˣ) :=
  (U Diag).bind (fun i => (U V).map (D.u P j i a.val))

/-- Unconditional law of the second mask (sec:packed). -/
def right := (U Index).bind fun j => (U Fˣ).map (fun a => D.w j a.val)

/-- The conditional first mask has the required two-sided frequency bound (sec:packed). -/
theorem first_change (j : Index) (a : Fˣ) : Rich (D.left P j a) (11/27) := by
  rw [show (11:ℝ)/27=1-16/27 by norm_num]
  apply rich P (by norm_num)
  intro x hx
  simp only [left,Draw.bind_E,Draw.map_E,P.swap x]
  exact D.rows.conditional P D.d D.balance j a.ne_zero hx

include P in
/-- The unconditional second mask has the required two-sided frequency bound (sec:packed). -/
theorem second_change : Rich D.right (57/100) := by
  rw [show (57:ℝ)/100=1-43/100 by norm_num]
  apply rich P (by norm_num)
  intro x hx
  simp only [right,Draw.bind_E,Draw.map_E]
  exact D.rows.frequency P D.q hx

end Design
#print axioms Design.available
#print axioms Design.first_change
#print axioms Design.second_change
end MIPStar.GapFormal.ScalePrice.Incidence
