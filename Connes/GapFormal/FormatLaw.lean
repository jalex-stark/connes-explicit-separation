import Connes.GapFormal.StyleVar

/-! Dinur/paper/costscaleprice.tex. Derive the 23 marginal weights of
SecantPacking from the specified test probabilities, including the
revised line/batch split and the uniform choice of prefix stage. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]
open SecantRun
open scoped Classical

/-- Full and prefix widths are common to the two endpoint types (sec:scaleprice). -/
def style (i : Format) : Style :=
  if i.val = 0 ∨ i.val = 21 then .line else if i.val = 1 ∨ i.val = 22 then .batch else
    if i.val = 2 then .full else .short

/-- Probability of a particular format within its assigned style (sec:scaleprice). -/
def fraction : Style → ℝ
  | .line => 1/2
  | .batch => 1/2
  | .full => 1
  | .short => 1/18

/-- Distribution of the physical formats conditional on a style (sec:scaleprice). -/
def profile (s : Style) (i : Format) := if style i = s then fraction s else 0

/-- Recover all 23 prescribed marginal probabilities from the four styles (sec:scaleprice). -/
lemma physical_width (i : Format) :
    W.h 1 .line*profile .line i + W.h 1 .batch*profile .batch i +
      W.h 1 .full*profile .full i + W.h 1 .short*profile .short i = marginal i := by
  let rep : Style → Format
    | .line => 0
    | .batch => 1
    | .full => 2
    | .short => 3
  have e : marginal i = marginal (rep (style i)) := by fin_cases i <;> rfl
  rw [e]
  unfold profile
  cases style i <;> simp [rep,W.h,fraction,marginal,SecantRun.weights] <;>
    norm_num [W.P,W.J,W.A,W.I,W.C,W.B,W.L,W.R,W.u,W.F,W.both]

namespace Menu
variable (m : Menu X) (f : X → Format)

/-- The only remaining format checks are conditional on each of four single-prompt laws
(sec:scaleprice). -/
def Profile : Prop := ∀ s i, (m.side s).E (fun x => if f x = i then 1 else 0) = profile s i

variable {m f} (h : m.Profile f)
include h

/-- A correct format profile implies support on the indicated style (sec:scaleprice). -/
theorem Profile.typed : m.Typed (fun x => style (f x)) := by
  intro s x hx
  have e := h s (f x)
  by_contra ne
  rw [profile,if_neg ne] at e
  have hpos : 0 < (m.side s).E (fun y => if f y = f x then 1 else 0) := by
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f:=fun y => (m.side s).w y * (if f y = f x then 1 else 0)) ?_ (mem_univ x))
    · simpa using lt_of_le_of_ne ((m.side s).pos x) (Ne.symm hx)
    · intro y _
      dsimp only
      split <;> simp [(m.side s).pos y]
  exact hpos.ne e.symm

variable (v : m.Valid) (V : X → X → D → D → Bool)
include v

/-- Both players see precisely the stipulated distribution of widths (sec:scaleprice). -/
theorem Profile.both :
    push (fun z : X × X => (m.physical V).μ z.1 z.2) (fun z => f z.1) = marginal ∧
    push (fun z : X × X => (m.physical V).μ z.1 z.2) (fun z => f z.2) = marginal := by
  unfold Profile at h
  constructor <;> funext i
  · have e := m.left v 1 (fun x => if f x = i then 1 else 0)
    simp only [h,physical_width] at e
    simpa only [push,physical,m.pair,W.total,div_one,integrate,mul_ite,mul_one,mul_zero] using e
  · have e := m.right v 1 (fun x => if f x = i then 1 else 0)
    simp only [h,physical_width] at e
    simpa only [push,physical,m.pair,W.total,div_one,integrate,mul_ite,mul_one,mul_zero] using e

end Menu
end MIPStar.GapFormal.ScalePrice
