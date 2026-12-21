import Connes.Dinur.BridgeFiber.Plan
import Deprecated.Connes.Dinur.BridgeFiber.Domination

/-! Declarations formerly in `Connes.Dinur.BridgeFiber.Plan` that no main theorem uses. -/

/-!
A concrete one-sided scheme with arbitrary flags, varying prefix spaces,
and a common fixed seed type. Flags may retain a uniform representative of
their exposed fiber. The disintegration theorem applies whenever the integrand
observes only the exposure, not the choice of representative.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.BridgeJoin
open Finset

section Base

variable {K V Y : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [Fintype V] [DecidableEq V] [DecidableEq Y]

/-- Expose H j on a uniform j, then resample i uniformly from that fiber. -/
theorem disintegrate (H : V →ₗ[K] Y) (f : Y → V → ℝ) :
    (∑ j, fair V j * ∑ i, uniformOn (fiber H j) i * f (H j) i) =
      ∑ i, fair V i * f (H i) i := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have ht : 0 < (fiber H i).card := card_pos.mpr ⟨i, mem_fiber.mpr rfl⟩
  calc
    _ = ∑ j, uniformOn (fiber H i) j * (fair V i * f (H i) i) := by
      refine sum_congr rfl fun j _ => ?_
      rw [uniformOn_fiber_symm]
      by_cases h : H j = H i
      · rw [h, mul_left_comm]
        rfl
      · simp [uniformOn, present, h]
    _ = _ := by rw [← sum_mul, uniformOn_total ht, one_mul]

end Base

namespace Plan

variable {F X K V Y W : Type} {Z : X → Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
  [Fintype V] [Fintype W] [DecidableEq Y]
  (P : Plan F X K V Y W Z)

variable [∀ x, Fintype (Z x)]

variable [∀ x, DecidableEq (Z x)]

variable [Fintype (V →ₗ[K] W)]

theorem raw_total (x : X) (i : V) : ∑ s, P.raw x i s = 1 := by
  simpa only [raw, factor, mul_assoc] using prefix_seed_total (P.C x) (P.onto x) (P.b x) i

variable [DecidableEq V]

theorem seed_le (f : F) (s : Seed K V W) :
    P.scheme.seed f s ≤ fair (Seed K V W) s / P.g :=
  seed_domination_of_lower (P.π f) (P.rep f) (zero_lt_one.trans P.large)
    (P.lower f) P.g_pos le_rfl s

end Plan

#print axioms disintegrate
#print axioms Plan.raw_total

end MIPStar.Connes.Dinur.BridgeFiber
