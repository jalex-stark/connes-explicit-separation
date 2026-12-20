import Connes.GapFormal.CorrectPairs

/-! costdirections.tex, eq:contract. Contraction on injectively indexed directions. -/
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

variable [Fintype I] [Nonempty I] (f : FunctionOn F) (m : I → F)
local notation "Dirs" => (Draw.uniform I)

/-- Average correction error over the indexed directions (eq:contract). -/
def eta := (Dirs).E fun i => err f (m i)

/-- Bound the mean variance of mismatch indicators by the variance at the mean error
(eq:contract). -/
lemma indicator : (Dirs).E (fun i => Moving.variance (Pts) (lossAt f (m i))) ≤
    eta f m*(1-eta f m) := by
  have k := sub_nonneg.mp (variance_pos (Dirs) (fun i => err f (m i)))
  simp only [err_var,show ∀ x : ℝ, x*(1-x) = x-x^2 by intro x; ring,Draw.sub,eta]
  linarith only [k]

/-- One step, including the mean-square improvement from costmean.tex (eq:contract). -/
theorem ordered_contract [CharP F 2] (q : Fintype.card F = 2^18) (h : Function.Injective m)
    {t : ℝ} (p : 0 ≤ t) (e : ∀ i, err f (m i) ≤ Plane.cutoff-t) :
    (Dirs).E (fun i => eta (improve f (m i)) m)*t^2 ≤
      (17/Fintype.card I)*(eta f m*(1-eta f m)) := by
  have k := ordered (Dirs) (fun i j => err (improve f (m i)) (m j))
    (fun i j => lineVar (lossAt f (m i)) (m j)) (t^2)
    (fun i j => pair q f _ _ p (e i) (e j))
  have g := (Dirs).mono fun i => reverse_bound (lossAt f (m i)) m h
  rw [Draw.scale] at g
  exact k.trans (g.trans (mul_le_mul_of_nonneg_left (indicator f m) (by positivity)))

#print axioms ordered_contract
end MIPStar.GapFormal.ScalePrice.Correction
