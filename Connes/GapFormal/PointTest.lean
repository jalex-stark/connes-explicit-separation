import Connes.GapFormal.SampledStages
import Connes.GapFormal.LastMean

/-! Dinur/paper/costdirect.tex, last claim on the full vector. Couple
the P test and the A test by an independent second line at the same point. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler
variable (a : Sampler d X R)

/-- Anchor, continuation, two sampled lines and their orientation (sec:direct). -/
abbrev Exam (T R X : Type) := T × R × X × X × Bool

/-- First line inspected against the full answer. Second line auxiliary. The coin is true if the
full player is on the right (sec:direct). -/
def exam : Draw (Exam T R X) :=
  a.tape.bind fun z => ((a.through z.1 z.2).product
    ((a.through z.1 z.2).product coin)).map fun p => (z.1,z.2,p)

/-- Evaluate the endpoint experiment by both coin choices on a common tape (sec:direct). -/
lemma exam_E (v : Exam T R X → ℝ) :
    a.exam.E v = a.tape.E fun z => (a.through z.1 z.2).E fun x =>
    (a.through z.1 z.2).E fun y =>
    (v (z.1,z.2,x,y,false)+v (z.1,z.2,x,y,true))/2 := by
  simp only [exam,Draw.bind_E,Draw.map_E,Draw.product_E,coin_E]

/-- Read an observable of the designated line by averaging away the second line (sec:direct). -/
lemma by_line (b e : T → R → X → ℝ) :
    a.exam.E (fun z => if z.2.2.2.2 then e z.1 z.2.1 z.2.2.1 else b z.1 z.2.1 z.2.2.1) =
    a.tape.E (fun z => (a.through z.1 z.2).E fun x => (b z.1 z.2 x+e z.1 z.2 x)/2) := by
  simp only [exam_E,Bool.false_eq_true,if_false,if_true,Draw.const]

/-- Read an observable of the auxiliary line by averaging away the first line (sec:direct). -/
lemma by_extra (b e : T → R → X → ℝ) :
    a.exam.E (fun z =>
      if z.2.2.2.2 then e z.1 z.2.1 z.2.2.2.1 else b z.1 z.2.1 z.2.2.2.1) =
    d.sample.E (fun i => a.data.E fun r =>
      (a.through i r).E fun x => (b i r x+e i r x)/2) := by
  simp only [exam_E,Bool.false_eq_true,if_false,if_true,Draw.const,tape,Draw.product_E]

/-- The line and full prompt have exactly the observed A law (sec:direct). -/
lemma by_both (v : X → X → ℝ) :
    a.exam.E (fun z => if z.2.2.2.2 then v z.2.2.1 (a.full z.1 z.2.1)
      else v (a.full z.1 z.2.1) z.2.2.1) = E₂ (fair a.menu.A) v := by
  rw [a.by_line (fun i r x => v (a.full i r) x) (fun i r x => v x (a.full i r))]
  simp only [E₂,fair_E,menu,inspectLine,Draw.bind_E,Draw.map_E,div_eq_mul_inv,
    Draw.scale',Draw.add]
  rw [add_comm]
  rfl

/-- The legal placements of the last-point comparison. The first coordinate of the point is the
parameter, so reading uses no line index (sec:direct). -/
structure PointTest (c : Claims d D R) (V : X → X → D → D → Bool) where
  value : T → R → D → F
  law : ∀ i (v : X → X → ℝ), a.data.E (fun r => (a.through i r).E fun x =>
    (a.through i r).E fun y => v x y) = (a.loc i).P.E fun z => v z.1 z.2
  pair : ∀ i r x y, (a.through i r).w x ≠ 0 → (a.through i r).w y ≠ 0 →
    ∀ b e, V x y b e → value i r b = value i r e
  check : ∀ i r x, (a.through i r).w x ≠ 0 →
    ∀ b e, V x (a.full i r) b e → value i r b = c.tell i r (Fin.last 18) e
  reverse : ∀ i r x, (a.through i r).w x ≠ 0 →
    ∀ b e, V (a.full i r) x b e → c.tell i r (Fin.last 18) b = value i r e

end Sampler

namespace DrawCost
/-- An inequality on the support suffices for comparison of expectations (sec:direct). -/
theorem on_support {K : Type} [Fintype K] (p : Draw K) {f g : K → ℝ}
    (h : ∀ x, p.w x ≠ 0 → f x ≤ g x) : p.E f ≤ p.E g := by
  refine sum_le_sum fun x _ => ?_
  by_cases e : p.w x = 0
  · simp only [e,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (h x e) (p.pos x)
end DrawCost

#print axioms Sampler.exam_E
#print axioms Sampler.by_both
#print axioms Sampler.PointTest
#print axioms DrawCost.on_support
end MIPStar.GapFormal.ScalePrice
