import Connes.Dinur.BridgeFiber.Uniform
import Connes.Dinur.BridgeFiber.Motions

/-!
The affine sampler of §3. H may be singular. Every draw is a full-rank map
on ker H together with an unrestricted shift. The same law on these draws
works simultaneously for every surjective prefix projection and prefix value.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset
open scoped MatrixOrder

variable {K V Y W Z : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] [Fintype V] [DecidableEq Y] [DecidableEq Z]

/-- Fiber at the exposed index x. -/
def fiber (H : V →ₗ[K] Y) (x : V) : Finset V :=
  univ.filter (fun i => H i = H x)

/-- The output C of the indicated leading coordinates equals b. -/
def prefixSet (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z) (b : Z)
    (o : Coins H W) : Finset V :=
  (fiber H x).filter (fun i => C (output o i) = b)

@[simp] theorem mem_fiber {H : V →ₗ[K] Y} {x i : V} :
    i ∈ fiber H x ↔ H i = H x := by simp [fiber]

@[simp] theorem mem_prefixSet {H : V →ₗ[K] Y} {x i : V} {C : W →ₗ[K] Z}
    {b : Z} {o : Coins H W} :
    i ∈ prefixSet H x C b o ↔ H i = H x ∧ C (output o i) = b := by
  simp [prefixSet]

theorem affine_twoTransitive (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z) (b : Z)
    [Fintype (Coins H W)] :
    TwoTransitive (fair (Coins H W)) (fiber H x) (prefixSet H x C b) := by
  intro i hi j hj hij k hk l hl hkl
  rw [mem_fiber] at hi hj hk hl
  obtain ⟨e, he, u, _, hu, hv⟩ := affine_motion H hij hkl
    (hi.trans hj.symm) (hk.trans hl.symm) (hi.trans hk.symm)
  obtain ⟨σ, hσ⟩ := reindex_coins H W e he u
  refine ⟨σ, fun _ => rfl, ?_, ?_⟩
  · intro o
    simp only [mem_prefixSet, hi, hk, true_and]
    rw [← hu, hσ]
  · intro o
    simp only [mem_prefixSet, hj, hl, true_and]
    rw [← hv, hσ]

theorem prefix_card_eq (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b c : Z) (o : Coins H W) :
    (prefixSet H x C b o).card = (prefixSet H x C c o).card := by
  obtain ⟨w, hw⟩ := onto (c - b)
  obtain ⟨d, hd, hw'⟩ := o.1.property w
  apply card_equiv (Equiv.addRight d)
  intro i
  have out : C (output o (i + d)) = C (output o i) + (c - b) := by
    simp only [output, map_add, hw', hw]
    abel
  rw [mem_prefixSet, mem_prefixSet, Equiv.coe_addRight, map_add, hd, add_zero, out]
  apply and_congr Iff.rfl
  rw [← eq_sub_iff_add_eq, sub_sub_cancel]

variable [Fintype Z]

/-- For each individual draw, the retained fraction is exactly 1 / #Z. -/
theorem card_mul_prefix (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b : Z) (o : Coins H W) :
    (fiber H x).card = Fintype.card Z * (prefixSet H x C b o).card := by
  calc
    _ = ∑ c : Z, (prefixSet H x C c o).card :=
      card_eq_sum_card_fiberwise (f := fun i => C (output o i)) (fun _ _ => mem_univ _)
    _ = ∑ _c : Z, (prefixSet H x C b o).card :=
      sum_congr rfl fun c _ => prefix_card_eq H x C onto c b o
    _ = _ := by simp

theorem prefix_card (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b : Z) (o : Coins H W) :
    (prefixSet H x C b o).card = (fiber H x).card / Fintype.card Z := by
  rw [card_mul_prefix H x C onto b o, Nat.mul_div_cancel_left _ Fintype.card_pos]

theorem affine_sample (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b : Z) [Fintype (Coins H W)] [Nonempty (Coins H W)]
    (large : 1 < (fiber H x).card) :
    Sample (fair (Coins H W)) (fiber H x) (prefixSet H x C b)
      ((fiber H x).card / Fintype.card Z) := by
  refine ⟨fair_nonneg, fair_total _, large, ?_, fun _ => filter_subset _ _,
    prefix_card H x C onto b⟩
  obtain ⟨o⟩ := ‹Nonempty (Coins H W)›
  have hn := zero_lt_one.trans large
  rw [card_mul_prefix H x C onto b o] at hn
  rw [← prefix_card H x C onto b o]
  exact pos_of_mul_pos_right hn (Nat.zero_le _)

/-- No assumption on the rank of H. The coefficient is expressed using
the actual fiber size and the number of possible prefix values. -/
theorem design_affine [DecidableEq V] (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b : Z) [Fintype (Coins H W)] [Nonempty (Coins H W)]
    (large : 1 < (fiber H x).card) :
    Design (fair (Coins H W)) (uniformOn (fiber H x))
      (fun o => uniformOn (prefixSet H x C b o))
      (((Fintype.card Z : ℝ) - 1) / ((fiber H x).card - 1 : ℝ)) := by
  have h := affine_sample H x C onto b large
  have hc : coefficient (fiber H x).card ((fiber H x).card / Fintype.card Z) =
      ((Fintype.card Z : ℝ) - 1) / ((fiber H x).card - 1 : ℝ) := by
    obtain ⟨o⟩ := ‹Nonempty (Coins H W)›
    have hp := h.size_pos
    rw [← prefix_card H x C onto b o] at hp
    have ht : ((prefixSet H x C b o).card : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold coefficient
    rw [← prefix_card H x C onto b o, card_mul_prefix H x C onto b o,
        Nat.cast_mul, mul_div_cancel_right₀ _ ht]
  rw [← hc]
  exact design_of_twoTransitive h (affine_twoTransitive H x C b)

theorem affine_variance [DecidableEq V] (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b : Z) [Fintype (Coins H W)] [Nonempty (Coins H W)]
    (large : 1 < (fiber H x).card) {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : V → Op ι) (pos : ∀ i, 0 ≤ E i) (le : ∀ i, E i ≤ 1) :
    (∑ o : Coins H W, fair (Coins H W) o •
      ((mix (uniformOn (prefixSet H x C b o)) E - mix (uniformOn (fiber H x)) E) *
       (mix (uniformOn (prefixSet H x C b o)) E - mix (uniformOn (fiber H x)) E))) ≤
    (((Fintype.card Z : ℝ) - 1) / ((fiber H x).card - 1 : ℝ)) •
      (mix (uniformOn (fiber H x)) E -
        mix (uniformOn (fiber H x)) E * mix (uniformOn (fiber H x)) E) :=
  variance (design_affine H x C onto b large) E pos le

#print axioms affine_twoTransitive
#print axioms card_mul_prefix
#print axioms design_affine
#print axioms affine_variance

end MIPStar.Connes.Dinur.BridgeFiber
