import Connes.Dinur.BridgeFiber.Plan
import Connes.Dinur.BridgeFiber.Flags

/-! Inspected prefix positions are determined by the exposed fiber. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
namespace Plan

variable {F X K V Y W : Type} {Z : X → Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
  [Fintype V] [Fintype W] [DecidableEq Y]
  (P : Plan F X K V Y W Z)

/-- Inspect each prefix hit whose leading rows factor through H via a surjection. -/
def selected (H : V →ₗ[K] Y) (i : V) (x : X) (s : Seed K V W) : Prop :=
  (P.C x (s.1 i + s.2) = P.b x) ∧
    ∃ T : Y →ₗ[K] Z x, Function.Surjective T ∧ (P.C x).comp s.1 = T.comp H

/-- Choosing any representative in the same fiber leaves inspection unchanged. -/
theorem selected_iff {H : V →ₗ[K] Y} {i j : V} (hij : H i = H j)
    (x : X) (s : Seed K V W) :
    P.selected H i x s ↔ P.selected H j x s := by
  have step {a b : V} (h : H a = H b) : P.selected H a x s → P.selected H b x s := by
    rintro ⟨ha, T, onto, fac⟩
    have eq : P.C x (s.1 b) = P.C x (s.1 a) := by
      change ((P.C x).comp s.1) b = ((P.C x).comp s.1) a
      rw [fac, LinearMap.comp_apply, LinearMap.comp_apply, h]
    refine ⟨?_, T, onto, fac⟩
    rw [map_add, eq, ← map_add]
    exact ha
  exact ⟨step hij, step hij.symm⟩

variable [∀ x, Fintype (Z x)] [∀ x, DecidableEq (Z x)]

theorem conditional_hit (f : F) (x : X) (i : V) (s : Seed K V W)
    (h : P.conditional f x i s ≠ 0) : P.C x (s.1 i + s.2) = P.b x := by
  by_contra bad
  exact h (by simp only [conditional, factor, if_neg bad, mul_zero])

variable [Fintype (V →ₗ[K] W)]

theorem raw_hit (x : X) (i : V) (s : Seed K V W) (h : P.raw x i s ≠ 0) :
    P.C x (s.1 i + s.2) = P.b x := by
  by_contra bad
  exact h (by simp only [raw, factor, if_neg bad, mul_zero])

variable [DecidableEq V]

/-- The base distribution is supported on its flag's affine fiber. -/
theorem base_fiber (f : F) (i : V) (h : P.scheme.base f i ≠ 0) :
    P.π f i = P.π f (P.rep f) := by
  by_contra bad
  exact h (by simp [scheme, uniformOn, present, bad])

theorem selected_base (f : F) (i : V) (h : P.scheme.base f i ≠ 0)
    (x : X) (s : Seed K V W) :
    P.selected (P.π f) i x s ↔ P.selected (P.π f) (P.rep f) x s :=
  P.selected_iff (P.base_fiber f i h) x s

end Plan

#print axioms Plan.selected_iff
#print axioms Plan.conditional_hit
#print axioms Plan.raw_hit
#print axioms Plan.base_fiber
#print axioms Plan.selected_base

end MIPStar.Connes.Dinur.BridgeFiber
