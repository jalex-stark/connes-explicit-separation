import Connes.GapFormal.PlaneContract

/-! costdirections.tex. Translate along a fixed direction without changing the law. -/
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


/-- Translate a point along the specified slope (sec:directions). -/
def shift (x : Point F) (s t : F) := x+t • direction s

omit [Fintype F] in
/-- Translations in a single direction add (sec:directions). -/
lemma twice (x : Point F) (s t u : F) :
    shift (shift x s t) s u = shift x s (t+u) := by
  rw [shift,shift,shift,add_smul,add_assoc]

omit [Fintype F] in
/-- Translations along different directions commute (sec:directions). -/
lemma other (x : Point F) (s t u v : F) :
    shift (shift x s t) u v = shift (shift x u v) s t := by
  unfold shift
  exact add_right_comm ..

omit [Fintype F] in
/-- Translate by moving the parameter on the same named line (sec:directions). -/
lemma run_shift (x : Point F) (s t : F) :
    shift x s t = run (name x s) (x 0+t) := by
  unfold shift
  conv_lhs => lhs; rw [← line_point x s]
  rw [run,run,Curve.slope,add_smul,add_assoc]

omit [Fintype F] in
/-- A translation preserves the name of its line (sec:directions). -/
lemma same_name (x : Point F) (s t : F) : name (shift x s t) s = name x s := by
  rw [run_shift]
  simpa only [Curve.slope] using point_line (name x s) (x 0+t)

/-- Average a scalar function along a translated direction (sec:directions). -/
def along (f : Point F → ℝ) (s : F) (x : Point F) := (Par).E fun t => f (shift x s t)

/-- The line mean is invariant under translations on its line (sec:directions). -/
lemma along_const (f : Point F → ℝ) (s : F) (x : Point F) (t : F) :
    along f s (shift x s t) = along f s x := by
  simp only [along,twice]
  exact uniform_equiv (Equiv.addLeft t) (fun u => f (shift x s u))

/-- Translation preserves the uniform point measure (sec:directions). -/
lemma preserved (f : Point F → ℝ) (s t : F) :
    (Pts).E (fun x => f (shift x s t)) = (Pts).E f :=
  uniform_equiv (Equiv.addRight (t • direction s)) f

/-- Averaging along a direction preserves the uniform mean (sec:directions). -/
lemma along_E (f : Point F → ℝ) (s : F) : (Pts).E (along f s) = (Pts).E f := by
  unfold along
  rw [Draw.flip]
  simp only [preserved,Draw.const]

#print axioms run_shift
#print axioms along_E
end MIPStar.GapFormal.ScalePrice.Correction
