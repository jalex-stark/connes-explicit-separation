import Connes.GapFormal.FirstPayload

/-! costfirst.tex. Honest 68, arbitrary individual 1839 and line 2295. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))
variable (c : Check) (d : Bool) (p : Pair F)

variable (w : Weight F)
/-- Payload after evaluating the selected label on the current point (sec:intermediate). -/
def polyH (l : Wide.Outcome F) (z : Wide.V F) :=
  payload r e c d p w z (read l z)

/-- Bound the payload degree from the path and label bounds (sec:intermediate). -/
lemma along {n m : ℕ} {l : Wide.Outcome F} {z : F → Wide.V F}
    (h : ∀ i, Degree 1 (fun t => z t i))
    (g : Degree n (fun t => read l (z t))) (k : Degree m (fun t => mark w.1 (z t))) :
    Degree (m + max (56+3*n) (4*n)) (fun t => polyH r e c d p w l (z t)) := by
  refine k.mul (Degree.sum (v:=fun i t => w.2 i * terms r e c d p (z t) (read l (z t)) i)
    fun i => scale _ ?_)
  exact terms_degree r e c d p z h g i

/-- Honest payloads have individual degree at most 68 (sec:intermediate). -/
theorem small (a : Record F) : Individual 68 (polyH r e c d p w (some (encode r e a))) := by
  intro j z
  refine along r e c d p w (z:=fun t => Function.update z j t) (n:=3) (m:=3)
    (smUpdate z j) ?_ (mark_small _ j z)
  simp only [read,label,Option.getD_some,encode]
  exact honest_ind r e a j z

/-- Arbitrary decoded payloads have individual degree at most 1839 (sec:intermediate). -/
theorem axis (l : Wide.Outcome F) : Individual 1839 (polyH r e c d p w l) := by
  intro j z
  exact along r e c d p w (z:=fun t => Function.update z j t)
    (smUpdate z j) (individual l j z) (mark_small _ j z)

/-- Arbitrary decoded payloads have line degree at most 2295 (sec:intermediate). -/
theorem line (l : Wide.Outcome F) (x u : Wide.V F) :
    Degree 2295 (fun t => polyH r e c d p w l (Wide.shift x u t)) := by
  have h (i) : Degree 1 (fun t : F => Wide.shift x u t i) := by
    simp only [Wide.shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (Degree.const 1 _).add (Wide.linear _)
  exact along r e c d p w (z:=Wide.shift x u) (l:=l) (n:=459)
    h ((label l).prop u x) (mark_path _ _ h)

#print axioms small
#print axioms axis
#print axioms line
end MIPStar.GapFormal.ScalePrice.First
