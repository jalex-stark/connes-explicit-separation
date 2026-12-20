import Connes.GapFormal.CorrectBest

/-! costdirections.tex. Parameter translation of the chosen nearest report. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

variable (f : FunctionOn F) (x : Point F) (s : F)

/-- Evaluate the chosen correction along its line after translation (sec:directions). -/
lemma improve_shift (t : F) :
    improve f s (shift x s t) = readAt (x 0+t) (report f (name x s)) := by
  rw [improve,same_name,run_shift,param]

/-- The corrected function has degree at most fourteen along the chosen slope (sec:directions). -/
lemma improve_degree :
    Degree 14 (fun t => improve f s (shift x s t)) := by
  simp only [improve_shift]
  have k : Degree 14 (fun t => readAt t (report f (name x s))) :=
    ⟨poly (n:=14) (report f (name x s)),poly_degree _,fun _ => rfl⟩
  exact k.compose ((Degree.const 1 (x 0)).add Degree.identity)

/-- The conditional discrepancy equals nearest report error on that line (sec:directions). -/
lemma along_loss : along (lossAt f s) s x = errLine f (name x s) := by
  let w := name x s
  rw [along]
  simp only [lossAt,improve_shift]
  simp only [run_shift]
  exact (uniform_equiv (Equiv.addLeft (x 0)) (fun t => δ₀ (f (run w t))
    (readAt t (report f w)))).trans (word_err f w _)

/-- Compute directional correction cost by averaging the line errors (sec:directions). -/
lemma err_line : err f s = (Pts).E (fun y => errLine f (name y s)) := by
  rw [err,← along_E _ s]
  exact (Pts).cong fun y => along_loss f y s

/-- Mean correction cost over slopes equals uniform line error (sec:directions). -/
lemma err_avg : (Par).E (err f) = (Draw.uniform (Line F)).E (errLine f) := by
  have k := incident (fun (_ : Point F) w => errLine f w)
  simp only [Draw.const] at k
  unfold err
  rw [← k,Draw.flip (Pts) (Par)]
  exact (Par).cong fun t => err_line f t

#print axioms improve_degree
#print axioms err_avg
end MIPStar.GapFormal.ScalePrice.Correction
