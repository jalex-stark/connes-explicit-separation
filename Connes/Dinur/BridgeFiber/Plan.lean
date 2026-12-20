import Connes.Dinur.BridgeJoin.Side
import Connes.Dinur.BridgeFiber.Domination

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

theorem uniformOn_fiber_symm (H : V →ₗ[K] Y) (j i : V) :
    uniformOn (fiber H j) i = uniformOn (fiber H i) j := by
  rw [uniformOn, uniformOn, fiber_card_eq H j, fiber_card_eq H i]
  simp [present, eq_comm]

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

theorem uniform_base (H : V →ₗ[K] Y) (i : V) :
    (∑ j, fair V j * uniformOn (fiber H j) i) = fair V i := by
  have ht : 0 < (fiber H i).card := card_pos.mpr ⟨i, mem_fiber.mpr rfl⟩
  simp_rw [uniformOn_fiber_symm H _ i]
  unfold fair
  rw [← mul_sum, uniformOn_total ht, mul_one]

end Base

/-- The rank test uses the entire output W for every letter. Prefixes may
live in different target spaces Z x. The minimum fiber size n supplies both
the uniform covariance coefficient and the common rank probability bound. -/
structure Plan (F X K V Y W : Type) (Z : X → Type)
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
    [Fintype V] [Fintype W] [DecidableEq Y] where
  π : F → (V →ₗ[K] Y)
  rep : F → V
  C : ∀ x, W →ₗ[K] Z x
  onto : ∀ x, Function.Surjective (C x)
  b : ∀ x, Z x
  n : ℕ
  large : 1 < n
  enough : Fintype.card W ≤ n
  lower : ∀ f, n ≤ (fiber (π f) (rep f)).card

namespace Plan

variable {F X K V Y W : Type} {Z : X → Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
  [Fintype V] [Fintype W] [DecidableEq Y]
  (P : Plan F X K V Y W Z)

def g : ℝ := 1 - ((Fintype.card W : ℝ) - 1) / P.n

theorem g_pos : 0 < P.g := by
  have hw : (Fintype.card W : ℝ) ≤ P.n := by exact_mod_cast P.enough
  have hn : 0 < (P.n : ℝ) := by exact_mod_cast zero_lt_one.trans P.large
  rw [g, sub_pos, div_lt_one hn]
  exact (sub_lt_self _ zero_lt_one).trans_le hw

theorem large_fiber (f : F) : 1 < (fiber (P.π f) (P.rep f)).card :=
  P.large.trans_le (P.lower f)

theorem enough_fiber (f : F) : Fintype.card W ≤ (fiber (P.π f) (P.rep f)).card :=
  P.enough.trans (P.lower f)

variable [∀ x, Fintype (Z x)]

theorem ratio_le (f : F) (x : X) :
    ((Fintype.card (Z x) : ℝ) - 1) / ((fiber (P.π f) (P.rep f)).card - 1 : ℝ) ≤
      ((Fintype.card (Z x) : ℝ) - 1) / (P.n - 1 : ℝ) := by
  have hz : 1 ≤ Fintype.card (Z x) := Fintype.card_pos
  have hn : 1 < (P.n : ℝ) := by exact_mod_cast P.large
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hz))
    (sub_pos.mpr hn) (sub_le_sub (by exact_mod_cast P.lower f) le_rfl)

variable [∀ x, DecidableEq (Z x)]

/-- The prefix density at a fixed index. -/
def factor (x : X) (i : V) (s : Seed K V W) : ℝ :=
  (Fintype.card (Z x) : ℝ) * (if P.C x (s.1 i + s.2) = P.b x then 1 else 0)

theorem factor_nonneg (x : X) (i : V) (s : Seed K V W) : 0 ≤ P.factor x i s := by
  unfold factor
  split <;> positivity

/-- Seed sampled with rank and prefix restrictions, conditional on the index. -/
def conditional (f : F) (x : X) (i : V) (s : Seed K V W) : ℝ :=
  seedLaw (P.π f) s * P.factor x i s

theorem conditional_nonneg (f : F) (x : X) (i : V) (s : Seed K V W) :
    0 ≤ P.conditional f x i s :=
  mul_nonneg (seedLaw_nonneg _ _) (P.factor_nonneg x i s)

variable [Fintype (V →ₗ[K] W)]

/-- Seed sampled with the prefix restriction alone. -/
def raw (x : X) (i : V) (s : Seed K V W) : ℝ :=
  fair (Seed K V W) s * P.factor x i s

theorem raw_nonneg (x : X) (i : V) (s : Seed K V W) : 0 ≤ P.raw x i s :=
  mul_nonneg (fair_nonneg s) (P.factor_nonneg x i s)

theorem raw_total (x : X) (i : V) : ∑ s, P.raw x i s = 1 := by
  simpa only [raw, factor, mul_assoc] using prefix_seed_total (P.C x) (P.onto x) (P.b x) i

theorem conditional_total (f : F) (x : X) (i : V) : ∑ s, P.conditional f x i s = 1 := by
  simpa only [conditional, factor, mul_assoc] using
    prefix_conditioned_total (P.π f) (P.rep f) (P.enough_fiber f) (P.C x) (P.onto x) (P.b x) i

theorem conditional_le (f : F) (x : X) (i : V) (s : Seed K V W) :
    P.conditional f x i s ≤ P.raw x i s / P.g := by
  have h := seed_domination_of_lower (P.π f) (P.rep f) (zero_lt_one.trans P.large)
    (P.lower f) P.g_pos le_rfl s
  simpa only [conditional, raw, div_mul_eq_mul_div] using
    mul_le_mul_of_nonneg_right h (P.factor_nonneg x i s)

variable [DecidableEq V]

def scheme : Scheme F (Seed K V W) X V where
  ratio f x := ((Fintype.card (Z x) : ℝ) - 1) / ((fiber (P.π f) (P.rep f)).card - 1 : ℝ)
  coeff x := ((Fintype.card (Z x) : ℝ) - 1) / (P.n - 1 : ℝ)
  seed f := seedLaw (P.π f)
  base f := uniformOn (fiber (P.π f) (P.rep f))
  hit f x := seedCond (P.π f) (P.rep f) (P.C x) (P.b x)
  design f x := design_seed (P.π f) (P.rep f) (P.C x) (P.onto x) (P.b x)
    (P.large_fiber f) (P.enough_fiber f)
  bound := P.ratio_le

/-- The two sampling orders agree pointwise on every branch. -/
theorem density (f : F) (x : X) (i : V) (s : Seed K V W) :
    P.scheme.seed f s * P.scheme.hit f x s i =
      P.scheme.base f i * P.conditional f x i s := by
  simpa only [scheme, conditional, factor, mul_assoc] using
    seed_density (P.π f) (P.rep f) (P.C x) (P.onto x) (P.b x) s i

theorem seed_le (f : F) (s : Seed K V W) :
    P.scheme.seed f s ≤ fair (Seed K V W) s / P.g :=
  seed_domination_of_lower (P.π f) (P.rep f) (zero_lt_one.trans P.large)
    (P.lower f) P.g_pos le_rfl s

end Plan

#print axioms disintegrate
#print axioms uniform_base
#print axioms Plan.scheme
#print axioms Plan.density
#print axioms Plan.conditional_total
#print axioms Plan.raw_total
#print axioms Plan.conditional_le

end MIPStar.Connes.Dinur.BridgeFiber
