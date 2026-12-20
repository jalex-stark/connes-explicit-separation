import Connes.GapFormal.ScaleFromCubic
import Connes.GapFormal.Correlated

/-! Dinur/paper/costpower.tex, eq:quadratic. One side after fixing
the inspected hyperplane. We only use pairwise independence outside it. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {O I X ι : Type} [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype ι] [DecidableEq ι] {p : Draw I} {z : O → I → X}
local notation "UX" => Draw.uniform X


/-- The one- and two-coordinate marginal laws on a fiber (eq:quadratic). -/
structure Letters (p : Draw I) (z : O → I → X) : Prop where
  one : ∀ a f, p.E (fun i => f (z a i)) = (UX).E f
  two : ∀ a b, a ≠ b → ∀ f : X → X → ℝ,
    p.E (fun i => f (z a i) (z b i)) = (UX).E fun x => (UX).E (f x)

namespace Letters
variable (h : Letters p z)
include h

omit [DecidableEq X] in
/-- Each fresh position has the uniform law needed for conditioning (eq:quadratic). -/
lemma law (a : O) : Lawful p (z a) (fun _ => ()) (Draw.point ()) := by
  intro f
  simp only [Draw.point_E]
  exact h.one a (fun x => f x ())

/-- Conditional law of the whole address given one outside letter (eq:quadratic). -/
def given (a : O) (x : X) : Draw I :=
  givenAt p (z a) _ _ (h.law a) x

/-- Recover a scalar expectation by averaging conditional draws (eq:quadratic). -/
lemma recover (a : O) (f : X → I → ℝ) :
    (UX).E (fun x => (h.given a x).E (f x)) = p.E (fun i => f (z a i) i) :=
  reconstruct _ _ _ _ (h.law a) _

omit [Fintype ι] [DecidableEq ι] in
/-- Recover a matrix expectation by averaging conditional draws (eq:quadratic). -/
lemma cond (a : O) (T : X → I → Op ι) :
    mix (UX).w (fun x => mix (h.given a x).w (T x)) =
      mix p.w (fun i => T (z a i) i) :=
  m_cond _ _ _ _ (h.law a) _

omit [DecidableEq X] [Fintype ι] [DecidableEq ι] in
/-- Average a function of one fresh letter under its uniform law (eq:quadratic). -/
lemma letter (a : O) (T : X → Op ι) :
    mix p.w (fun i => T (z a i)) = mix (UX).w T := by
  ext i j; apply Complex.ext
  · simp only [m_re]; exact h.one a (fun x => (T x i j).re)
  · simp only [m_im]; exact h.one a (fun x => (T x i j).im)

omit [DecidableEq X] [DecidableEq ι] in
/-- At distinct fresh positions pairwise independence factors the matrix product mean
(eq:quadratic). -/
lemma pairMix {a b : O} (ne : a ≠ b) (U V : X → Op ι) :
    mix p.w (fun i => U (z a i)*V (z b i)) = mix (UX).w U * mix (UX).w V := by
  rw [← m_right]
  simp_rw [← m_left]
  ext i j; apply Complex.ext
  · simp only [m_re]; exact h.two _ _ ne (fun x y => ((U x * V y) i j).re)
  · simp only [m_im]; exact h.two _ _ ne (fun x y => ((U x * V y) i j).im)

end Letters
#print axioms Letters.recover
#print axioms Letters.cond
#print axioms Letters.pairMix
end MIPStar.GapFormal.Power
