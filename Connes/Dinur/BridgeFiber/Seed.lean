import Connes.Dinur.BridgeFiber.Rank

/-!
A flag-independent ambient seed type. Bad maps receive probability zero
and the unconditioned fiber distribution, so all conditional distributions
are normalized, even on null branches.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset
open scoped Classical

/-- All matrices and unrestricted shifts. This type does not depend on H. -/
abbrev Seed (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] := (V →ₗ[K] W) × W

variable {K V Y W Z : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

def toSeed {H : V →ₗ[K] Y} (o : Coins H W) : Seed K V W := (o.1.val, o.2)

theorem toSeed_injective (H : V →ₗ[K] Y) (W : Type) [AddCommGroup W] [Module K W] :
    Function.Injective (toSeed (H := H) (W := W)) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun s : Seed K V W => s.2) h)

def seedLaw (H : V →ₗ[K] Y) (s : Seed K V W) : ℝ :=
  if Full H s.1 then (Nat.card (Coins H W) : ℝ)⁻¹ else 0

theorem seedLaw_nonneg (H : V →ₗ[K] Y) (s : Seed K V W) : 0 ≤ seedLaw H s := by
  unfold seedLaw
  split <;> positivity

theorem seedLaw_of_not_full {H : V →ₗ[K] Y} {s : Seed K V W} (bad : ¬ Full H s.1) :
    seedLaw H s = 0 := if_neg bad

theorem seedLaw_toSeed {H : V →ₗ[K] Y} [Fintype (Coins H W)] (o : Coins H W) :
    seedLaw H (toSeed o) = fair (Coins H W) o := by
  simp [seedLaw, toSeed, o.1.property, Nat.card_eq_fintype_card, fair]

theorem sum_seedLaw (H : V →ₗ[K] Y) [Fintype (V →ₗ[K] W)] [Fintype W]
    [Fintype (Coins H W)] (f : Seed K V W → ℝ) :
    (∑ s, seedLaw H s * f s) = ∑ o : Coins H W, fair (Coins H W) o * f (toSeed o) := by
  calc
    _ = ∑ s ∈ (univ : Finset (Coins H W)).image toSeed, seedLaw H s * f s := by
      symm
      refine sum_subset (subset_univ _) fun s _ hs => ?_
      have bad : ¬ Full H s.1 := by
        intro good
        exact hs (mem_image.mpr ⟨(⟨s.1, good⟩, s.2), mem_univ _, rfl⟩)
      rw [seedLaw_of_not_full bad, zero_mul]
    _ = _ := by
      rw [sum_image (toSeed_injective H W).injOn]
      simp_rw [seedLaw_toSeed]

section Conditional

variable [Fintype V] [DecidableEq V] [DecidableEq Y] [DecidableEq Z]

def seedCond (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z) (b : Z)
    (s : Seed K V W) : V → ℝ :=
  if h : Full H s.1 then uniformOn (prefixSet H x C b (⟨s.1, h⟩, s.2))
  else uniformOn (fiber H x)

theorem seedCond_toSeed {H : V →ₗ[K] Y} (x : V) (C : W →ₗ[K] Z) (b : Z)
    (o : Coins H W) :
    seedCond H x C b (toSeed o) = uniformOn (prefixSet H x C b o) := by
  simp [seedCond, toSeed, o.1.property]

theorem seedCond_of_not_full {H : V →ₗ[K] Y} (x : V) (C : W →ₗ[K] Z) (b : Z)
    {s : Seed K V W} (bad : ¬ Full H s.1) :
    seedCond H x C b s = uniformOn (fiber H x) := dif_neg bad

/-- Conditional index sampling on a good draw equals reweighting the base
by the prefix event, with the exact density of the prefix. -/
theorem prefix_density [Fintype Z] (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b : Z) (o : Coins H W) (i : V) :
    uniformOn (prefixSet H x C b o) i = uniformOn (fiber H x) i * Fintype.card Z *
      (if C (output o i) = b then 1 else 0) := by
  have hz : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hi : H i = H x
  · by_cases hc : C (output o i) = b
    · simp only [uniformOn, present, mem_prefixSet, mem_fiber, hi, hc,
        and_self, if_true, mul_one, card_mul_prefix H x C onto b o, Nat.cast_mul]
      rw [div_mul_eq_div_div, div_right_comm, div_mul_cancel₀ _ hz]
    · simp [uniformOn, present, hc]
  · simp [uniformOn, present, hi]

/-- Joint density identity, also valid on zero-probability seeds. -/
theorem seed_density [Fintype Z] (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b : Z) (s : Seed K V W) (i : V) :
    seedLaw H s * seedCond H x C b s i =
      uniformOn (fiber H x) i * seedLaw H s * (Fintype.card Z : ℝ) *
        (if C (s.1 i + s.2) = b then 1 else 0) := by
  by_cases h : Full H s.1
  · let o : Coins H W := (⟨s.1, h⟩, s.2)
    rw [seedCond, dif_pos h, prefix_density H x C onto b o]
    change seedLaw H s * (uniformOn (fiber H x) i * (Fintype.card Z : ℝ) *
        (if C (s.1 i + s.2) = b then 1 else 0)) = _
    ring
  · simp [seedLaw_of_not_full h]

/-- The design on a common ambient seed type for all flags H,x. -/
theorem design_seed [Fintype Z] [Fintype W] [Fintype (V →ₗ[K] W)]
    (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z) (onto : Function.Surjective C) (b : Z)
    (large : 1 < (fiber H x).card) (hw : Fintype.card W ≤ (fiber H x).card) :
    Design (seedLaw H) (uniformOn (fiber H x)) (seedCond H x C b)
      (((Fintype.card Z : ℝ) - 1) / ((fiber H x).card - 1 : ℝ)) := by
  letI := goodFintype H W
  letI := good_nonempty H x W hw
  have h := design_affine H x C onto b large
  refine ⟨seedLaw_nonneg H, ?_, h.base, h.base_total, ?_, ?_, ?_, ?_, h.nn⟩
  · simpa using (sum_seedLaw H (fun _ : Seed K V W => 1)).trans (by simpa using h.total)
  · intro s i
    unfold seedCond
    split <;> exact uniformOn_nonneg _ _
  · intro s
    by_cases hs : Full H s.1
    · rw [seedCond, dif_pos hs]
      exact h.cond_total (⟨s.1, hs⟩, s.2)
    · rw [seedCond_of_not_full x C b hs]
      exact h.base_total
  · intro i
    rw [sum_seedLaw H (fun s => seedCond H x C b s i)]
    simp only [seedCond_toSeed]
    exact h.first i
  · intro i j
    rw [sum_seedLaw H (fun s => seedCond H x C b s i * seedCond H x C b s j)]
    simp only [seedCond_toSeed]
    exact h.second i j

end Conditional

#print axioms seed_density
#print axioms design_seed

end MIPStar.Connes.Dinur.BridgeFiber
