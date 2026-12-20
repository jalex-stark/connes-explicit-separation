import Connes.GapFormal.SlotScreen

/-! costfirst.tex. Retain six ordered pairs of modes with exact coefficients. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform


/-- Weighted contribution of the six ordered pairs of active modes (sec:intermediate). -/
def six (f : Mode → Mode → ℝ) :=
  lineRate^2*f .line .line+lineRate*fullRate*(f .line .full+f .full .line)+
  fullRate^2*f .full .full+prefixRate*fullRate*((U Step).E (fun j => f (.prior j) .full)+
  (U Step).E (fun j => f .full (.prior j)))

/-- The full pilot law covers the six selected comparisons (sec:intermediate). -/
lemma retain (f : Mode → Mode → ℝ) (h : ∀ x y, 0 ≤ f x y) :
    six f ≤ lot.E fun x => lot.E (f x) := by
  have k (x : Mode) :
      lineRate*f x .line+fullRate*f x .full+
        prefixRate*(U Step).E (fun j => f x (.prior j)) ≤ lot.E (f x) := by
    rw [lot_E]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num [passRate]) (h _ _))
  have d (x : Mode) : 0 ≤ (U Step).E (fun j => f x (.prior j)) :=
    Draw.nn _ fun _ => h _ _
  have j (x : Mode) : fullRate*f x .full ≤ lot.E (f x) := by
    have a := k x
    unfold lineRate fullRate prefixRate at *
    linarith only [a,h x .line,d x]
  have t := (U Step).mono fun i => j (.prior i)
  rw [Draw.scale] at t
  have u : 0 ≤ lot.E (f .skip) := Draw.nn _ (h _)
  rw [lot_E]
  unfold six
  have a := k .line
  have b := k .full
  unfold lineRate fullRate prefixRate passRate at *
  linarith only [a,b,u,t,d .line]

/-- Exchange the six weighted comparisons with another finite expectation (sec:intermediate). -/
theorem six_E [Fintype Z] (μ : Draw Z) (f : Z → Mode → Mode → ℝ) :
    μ.E (fun z => six (f z)) = six (fun x y => μ.E fun z => f z x y) := by
  simp only [six,Draw.add,Draw.scale]
  rw [Draw.flip μ (U Step),Draw.flip μ (U Step)]

#print axioms retain
#print axioms six_E
end MIPStar.GapFormal.ScalePrice.First.Slot
