import Connes.GapFormal.CurveIncidence

/-! Dinur/paper/costdirections.tex sec:directions. The variance of
the line mean conditional on the hidden point, including any change
of coordinates used for the weighted sum game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

variable [Fintype F] (c : Chart F)

/-- Uniform variance is invariant under a finite bijection (sec:directions). -/
lemma equiv_var {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (g : Y → ℝ) :
    Moving.variance (Draw.uniform X) (fun x => g (e x)) =
      Moving.variance (Draw.uniform Y) g := by
  rw [Moving.variance,Moving.variance,uniform_equiv e g,
    uniform_equiv e (fun y => g y^2)]

/-- A uniform point and random incident slope give the uniform line law (sec:directions). -/
lemma marginal : (Draw.uniform (Point F)).bind (through c) = Draw.uniform (Line F) := by
  apply Draw.ext
  intro v
  rw [Draw.bind_E,through_E c (fun _ w => v w)]
  simp only [Draw.const]

/-- Mean of a line statistic conditional on its point (sec:directions). -/
def atPoint (v : Line F → ℝ) (x : Point F) := (through c x).E v

/-- Bound the conditional variance for arbitrary distinct slope choices (sec:directions). -/
theorem weighted [CharP F 2] {Ω : Type} [Fintype Ω] [Nonempty Ω] {m : Ω → F}
    (hm : Function.Injective m) (v : Ω → Tail F → ℝ) :
    Moving.variance (Draw.uniform (Point F))
      (fun x => (Draw.uniform Ω).E (fun o => v o (base (m o) (c x)))) ≤
    (17/Fintype.card Ω)*Moving.variance (Draw.uniform (Ω × Tail F))
      (fun z => v z.1 z.2) := by
  change Moving.variance _ (fun x => (Draw.uniform Ω).E
    (fun o => v o (base (m o) (c.toEquiv x)))) ≤ _
  rw [equiv_var c.toEquiv (fun x => (Draw.uniform Ω).E (fun o => v o (base (m o) x)))]
  exact Mixing.contract (fun o => probe (m o)) v (incidence hm) (by positivity)

/-- Averaging over incident lines contracts variance by seventeen divided by the field size
(sec:directions). -/
theorem line_var [CharP F 2] (v : Line F → ℝ) :
    Moving.variance (Draw.uniform (Point F)) (atPoint c v) ≤
    (17/Fintype.card F)*Moving.variance (Draw.uniform (Line F)) v := by
  let f : F ≃ F := Equiv.refl _
  have e := weighted c f.injective (fun o u => v (Fin.cons o u))
  have h := equiv_var (Fin.consEquiv (fun _ : Fin 18 => F)) v
  rw [← h]
  unfold atPoint through
  simp only [Draw.map_E]
  exact e

/-- Specialize the line variance bound to the physical field (sec:directions). -/
theorem line_bound [CharP F 2] (h : Fintype.card F = 2^18) (v : Line F → ℝ) :
    Moving.variance (Draw.uniform (Point F)) (atPoint c v) ≤
    W.s₀*Moving.variance (Draw.uniform (Line F)) v := by
  have e := line_var c v
  rw [h,show ((↑(2^18:ℕ)):ℝ) = 262144 by norm_num] at e
  exact e

#print axioms marginal
#print axioms weighted
#print axioms line_bound
end MIPStar.GapFormal.ScalePrice.Curve
