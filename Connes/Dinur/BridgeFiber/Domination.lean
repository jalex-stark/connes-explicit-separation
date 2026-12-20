import Connes.Dinur.BridgeFiber.Seed

/-! Pointwise density domination and exact normalization of the shift law. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset
open scoped Classical

variable {K V Y W Z : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] [Fintype W]

/-- An arbitrary lower bound on the good fraction gives pointwise domination. -/
theorem seed_domination_of_fraction [Fintype (V →ₗ[K] W)]
    (H : V →ₗ[K] Y) {g : ℝ} (hg : 0 < g)
    (h : g ≤ (Nat.card (GoodMaps H W) : ℝ) / Fintype.card (V →ₗ[K] W))
    (s : Seed K V W) : seedLaw H s ≤ fair (Seed K V W) s / g := by
  letI := goodFintype H W
  rw [Nat.card_eq_fintype_card] at h
  have hd : 0 < (Fintype.card (V →ₗ[K] W) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hd] at h
  have hc := (mul_pos hg hd).trans_le h
  by_cases hs : Full H s.1
  · rw [seedLaw, if_pos hs, fair, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
    field_simp
    first | exact h | nlinarith only [h]
  · rw [seedLaw_of_not_full hs]
    exact div_nonneg (fair_nonneg s) hg.le

/-- Condition on rank without ever changing the ambient seed type. -/
theorem seed_domination [Fintype V] [DecidableEq Y] [Fintype (V →ₗ[K] W)]
    (H : V →ₗ[K] Y) (x : V) {g : ℝ} (hg : 0 < g)
    (h : g ≤ 1 - ((Fintype.card W : ℝ) - 1) / (fiber H x).card)
    (s : Seed K V W) : seedLaw H s ≤ fair (Seed K V W) s / g := by
  letI := goodFintype H W
  refine seed_domination_of_fraction H hg ?_ s
  rw [Nat.card_eq_fintype_card]
  exact h.trans (full_fraction_lower H x W)

/-- A flag-independent version with an arbitrary common lower bound n. -/
theorem seed_domination_of_lower [Fintype V] [DecidableEq Y] [Fintype (V →ₗ[K] W)]
    (H : V →ₗ[K] Y) (x : V) {n : ℕ} (hn : 0 < n) (bound : n ≤ (fiber H x).card)
    {g : ℝ} (hg : 0 < g) (h : g ≤ 1 - ((Fintype.card W : ℝ) - 1) / n)
    (s : Seed K V W) : seedLaw H s ≤ fair (Seed K V W) s / g := by
  letI := goodFintype H W
  refine seed_domination_of_fraction H hg ?_ s
  rw [Nat.card_eq_fintype_card]
  exact h.trans (full_fraction_of_lower H x W hn bound)

section Prefix

variable [Fintype Z] [DecidableEq Z]

/-- With A and the actual index i fixed, density #Z on allowed shifts
is exactly normalized. Neither A nor H needs any rank hypothesis here. -/
theorem prefix_shift_total (C : W →ₗ[K] Z) (onto : Function.Surjective C) (b : Z)
    (A : V →ₗ[K] W) (i : V) :
    (∑ v, fair W v * (Fintype.card Z : ℝ) *
      (if C (A i + v) = b then 1 else 0)) = 1 := by
  have eq : (univ.filter (fun v => C (A i + v) = b)).card =
      (univ.filter (fun v => C v = 0)).card := by
    obtain ⟨w, hw⟩ := onto b
    apply card_equiv (Equiv.addRight (A i - w))
    intro v
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
    rw [show v + (A i - w) = A i + v - w from by abel, map_sub, hw, sub_eq_zero]
  simp only [fair, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, eq]
  have hw : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_linear_zero C onto)
  rw [Nat.cast_mul] at count
  field_simp
  nlinarith only [count]

private theorem product_prefix_total {B : Type} [Fintype B] [Nonempty B]
    (C : W →ₗ[K] Z) (onto : Function.Surjective C) (b : Z)
    (A : B → V →ₗ[K] W) (i : V) :
    (∑ s : B × W, fair (B × W) s * ((Fintype.card Z : ℝ) *
      (if C (A s.1 i + s.2) = b then 1 else 0))) = 1 := by
  have hp (d : B) (v : W) : fair (B × W) (d,v) = fair B d * fair W v := by
    simp [fair, Fintype.card_prod, mul_comm]
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (fair_total B)
  refine sum_congr rfl fun d _ => ?_
  simp only [hp, mul_assoc]
  rw [← mul_sum]
  have hh := prefix_shift_total C onto b (A d) i
  simp only [mul_assoc] at hh
  rw [hh, mul_one]

/-- Average over all matrices and shifts, with only the prefix restriction. -/
theorem prefix_seed_total [Fintype (V →ₗ[K] W)]
    (C : W →ₗ[K] Z) (onto : Function.Surjective C) (b : Z) (i : V) :
    (∑ s : Seed K V W, fair (Seed K V W) s * (Fintype.card Z : ℝ) *
      (if C (s.1 i + s.2) = b then 1 else 0)) = 1 := by
  simp only [mul_assoc]
  exact product_prefix_total C onto b (fun A => A) i

/-- Average over the common seed type with both the rank and prefix cutoffs. -/
theorem prefix_conditioned_total [Fintype V] [DecidableEq Y] [Fintype (V →ₗ[K] W)]
    (H : V →ₗ[K] Y) (x : V) (hw : Fintype.card W ≤ (fiber H x).card)
    (C : W →ₗ[K] Z) (onto : Function.Surjective C) (b : Z) (i : V) :
    (∑ s : Seed K V W, seedLaw H s * (Fintype.card Z : ℝ) *
      (if C (s.1 i + s.2) = b then 1 else 0)) = 1 := by
  letI := goodFintype H W
  letI := good_nonempty H x W hw
  simp only [mul_assoc]
  rw [sum_seedLaw H (fun s : Seed K V W => (Fintype.card Z : ℝ) *
    (if C (s.1 i + s.2) = b then 1 else 0))]
  exact product_prefix_total C onto b (fun A : GoodMaps H W => A.val) i

end Prefix

#print axioms seed_domination
#print axioms seed_domination_of_lower
#print axioms prefix_shift_total
#print axioms prefix_seed_total
#print axioms prefix_conditioned_total

end MIPStar.Connes.Dinur.BridgeFiber
