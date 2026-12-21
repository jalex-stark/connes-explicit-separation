import Connes.Dinur.BridgeFiber.Selected
import Deprecated.Connes.Dinur.BridgeFiber.Plan

/-! Declarations formerly in `Connes.Dinur.BridgeFiber.Selected` that no main theorem uses. -/

/-! Inspected prefix positions are determined by the exposed fiber. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
namespace Plan

variable {F X K V Y W : Type} {Z : X → Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
  [Fintype V] [Fintype W] [DecidableEq Y]
  (P : Plan F X K V Y W Z)

variable [∀ x, Fintype (Z x)] [∀ x, DecidableEq (Z x)]

variable [Fintype (V →ₗ[K] W)]

theorem raw_hit (x : X) (i : V) (s : Seed K V W) (h : P.raw x i s ≠ 0) :
    P.C x (s.1 i + s.2) = P.b x := by
  by_contra bad
  exact h (by simp only [raw, factor, if_neg bad, mul_zero])

variable [DecidableEq V]

end Plan

#print axioms Plan.raw_hit

end MIPStar.Connes.Dinur.BridgeFiber
