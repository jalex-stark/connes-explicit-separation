import Connes.GapFormal.CurveAxes

/-! Dinur/paper/costdirections.tex. The recovery alphabet consists
of all legal functions and one failure symbol. Use the zero label
for the unused predictions on failure. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Lists

/-- Alphabet of functions satisfying every directional degree restriction (sec:directions). -/
abbrev Label (F : Type) [Field F] := {f : Point F → F // Legal f}
/-- A legal function or the distinguished failure outcome (sec:directions). -/
abbrev Outcome (F : Type) [Field F] := Option (Label F)
/-- The identically zero function is a legal label (sec:directions). -/
def zero : Label F := ⟨fun _ => 0,fun _ _ => Degree.const 14 0⟩

/-- Decode a failure to the zero function when a total readout is needed (sec:directions). -/
def decoded (l : Outcome F) : Label F := l.getD zero
/-- Success means the outcome contains a legal function (sec:directions). -/
def ok (l : Outcome F) := l.isSome

/-- A legal label restricts to a degree-fourteen polynomial on a named line (sec:directions). -/
lemma line_degree (l : Label F) (w : Line F) :
    Degree 14 (fun t => l.val (run w t)) := l.property (Fin.cons 0 (Fin.tail w)) (w 0)

/-- Choose fifteen coefficients for the predicted line answer (sec:directions). -/
def answer (l : Outcome F) (w : Line F) : Word F :=
  (line_degree (decoded l) w).letters.choose

/-- The chosen coefficients evaluate to the decoded label along the entire line (sec:directions). -/
lemma predicts (l : Outcome F) (w : Line F) (t : F) :
    evalAt (n:=14) t (answer l w) = (decoded l).val (run w t) :=
  (line_degree (decoded l) w).letters.choose_spec t

variable [Fintype F] (s : Fin 18 ↪ F)
/-- Read the decoded label in chart coordinates (sec:directions). -/
def reading (l : Outcome F) (z : Point F) := (decoded l).val (chart s z)

/-- Evaluate a line word at the first chart coordinate of the point (sec:directions). -/
def scalar (z : Point F) (v : Word F) := evalAt (n:=14) (chart s z 0) v

/-- An incident predicted line returns exactly the chart-coordinate reading (sec:directions). -/
theorem accurate (l : Outcome F) (z : Point F) (w : Line F)
    (h : (through (chart s) z).w w ≠ 0) :
    scalar s z (answer l w) = reading s l z := by
  obtain ⟨t,_,rfl⟩ := Wire.preimage h
  rw [scalar,predicts,line_point]
  rfl

/-- Every decoded reading has individual degree at most fourteen (sec:directions). -/
theorem bound (l : Outcome F) : Individual 14 (reading s l) :=
  coordinates s (decoded l).property

variable (E : Fin 15 ↪ F) (p : Cell ↪ Grid)

/-- Extract the stored record from the selected information-set positions (sec:directions). -/
def record (l : Outcome F) : Record F := SumTest.restrict E p (reading s l)

/-- Any record extends to a label. No bound on degree beyond legality is imposed on the recovered
function (sec:directions). -/
def Capacity : Prop := ∀ v : Record F, ∃ l : Label F, record s E p (some l) = v

#print axioms predicts
#print axioms accurate
#print axioms bound
#print axioms Capacity
end MIPStar.GapFormal.ScalePrice.Codes
