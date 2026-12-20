import Connes.GapFormal.WideContract

/-! costlines.tex sec:planes. Uniform parameterized affine lines, including zero directions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
local notation "Pts" => (Draw.uniform X)
local notation "Lns" => (Draw.uniform (X × X))
local notation "Dirs" => (Draw.uniform (X × F))

/-- Evaluate an affine line at the given parameter (sec:planes). -/
def run (w : X × X) (t : F) := w.1+t • w.2
/-- Name a parameterized line through a point using its direction and parameter (sec:planes). -/
def through (x : X) (s : X × F) := (x-s.2 • s.1,s.1)
/-- Translate a point by a multiple of a direction (sec:planes). -/
def shift (x s : X) (t : F) := x+t • s

omit [Fintype F] [Fintype X] in
/-- Two directional translations commute (sec:planes). -/
lemma other (x s : X) (t : F) (u : X) (v : F) :
    shift (shift x s t) u v = shift (shift x u v) s t := by
  unfold shift
  exact add_right_comm ..

/-- Identify a line with its values at two distinct parameters (sec:planes). -/
def toPair {i j : F} (k : i ≠ j) : X × X ≃ X × X where
  toFun w := (run w i,run w j)
  invFun p := let s := (j-i)⁻¹ • (p.2-p.1)
              (p.1-i • s,s)
  left_inv w := by
    have a : run w j-run w i = (j-i) • w.2 := by unfold run; rw [sub_smul]; abel
    change (run w i-i • (j-i)⁻¹ • (run w j-run w i),(j-i)⁻¹ • (run w j-run w i)) = w
    rw [a,inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm k)),run,add_sub_cancel_right]
  right_inv p := by
    let s := (j-i)⁻¹ • (p.2-p.1)
    have a : (j-i) • s = p.2-p.1 := smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm k)) _
    rw [sub_smul] at a
    change (p.1 - i • s + i • s,p.1 - i • s + j • s) = p
    have d : p.1 - i • s + j • s = p.2 := by
      rw [sub_add_eq_add_sub,add_sub_assoc,a]
      abel
    rw [sub_add_cancel,d]

omit [Fintype F] in
/-- Distinct parameters give independent uniform points on a uniform line (sec:planes). -/
lemma pair {i j : F} (k : i ≠ j) (g : X → X → ℝ) :
    (Lns).E (fun w => g (run w i) (run w j)) = (Pts).E (fun x => (Pts).E (g x)) :=
  (uniform_equiv (toPair k) (fun z : X × X => g z.1 z.2)).trans (uniform_prod _)

omit [Fintype F] in
/-- Each fixed parameter gives a uniform point (sec:planes). -/
lemma single (i : F) (g : X → ℝ) :
    (Lns).E (fun w => g (run w i)) = (Pts).E g := by
  rw [uniform_prod,Draw.flip]
  simp only [run,show ∀ s : X, (Pts).E (fun x => g (x+i • s)) = (Pts).E g from
    fun s => uniform_equiv (Equiv.addRight _) g,Draw.const]

/-- Sampling a line and parameter gives a uniform point (sec:planes). -/
lemma points (g : X → ℝ) :
    (Lns).E (fun w => (Par).E fun i => g (run w i)) = (Pts).E g := by
  rw [Draw.flip]
  simp only [single,Draw.const]

/-- Reindex the point-conditioned law by a uniform line and parameter (sec:planes). -/
lemma incident (g : X → (X × X) → F → ℝ) :
    (Pts).E (fun x => (Dirs).E (fun d => g x (through x d) d.2)) =
    (Lns).E (fun w => (Par).E (fun i => g (run w i) w i)) := by
  simp only [uniform_prod]
  rw [Draw.flip,Draw.flip (Pts) (Pts) (fun x s => (Par).E fun i => g (run (x,s) i) (x,s) i)]
  refine (Pts).cong fun s => ?_
  rw [Draw.flip,Draw.flip (Pts) (Par) (fun x i => g (run (x,s) i) (x,s) i)]
  refine (Par).cong fun i => ?_
  rw [← uniform_equiv (Equiv.addRight (i • s))]
  simp only [through,run,Equiv.coe_addRight,add_sub_cancel_right]

#print axioms pair
#print axioms incident
end MIPStar.GapFormal.ScalePrice.Wide
