import Connes.Dinur.BridgeFiber.Counting

/-!
Rank cutoff for a fresh matrix. Count annihilation by a fixed nonzero
functional exactly, then take a union bound over nonzero functionals.
The exposure H is arbitrary and its fiber is always the actual support.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open Finset

variable {K V Y : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [Fintype V] [DecidableEq Y]

/-- Count rank failures, with no division or rounding of cardinalities. -/
theorem bad_card_mul (H : V →ₗ[K] Y) (x : V) (W : Type)
    [AddCommGroup W] [Module K W] [Fintype W]
    [Fintype (V →ₗ[K] W)] [Fintype (GoodMaps H W)] :
    (Fintype.card (V →ₗ[K] W) - Fintype.card (GoodMaps H W)) * (fiber H x).card ≤
      (Fintype.card W - 1) * Fintype.card (V →ₗ[K] W) := by
  classical
  letI : Fintype H.ker := Fintype.ofFinite _
  letI := dualFintype K W
  letI := dualFintype K H.ker
  let D := univ.erase (0 : Module.Dual K W)
  let miss (z : Module.Dual K W) := univ.filter (fun A => scalarRestriction H z A = 0)
  have cover : univ.filter (fun A : V →ₗ[K] W => ¬ Full H A) ⊆ D.biUnion miss := by
    intro A hA
    obtain ⟨z, hz, he⟩ := missed_functional (mem_filter.mp hA).2
    exact mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨hz, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have mass (z : Module.Dual K W) (hz : z ∈ D) :
      (miss z).card * (fiber H x).card = Fintype.card (V →ₗ[K] W) := by
    have onto := scalarRestriction_onto H (mem_erase.mp hz).1
    rw [fiber_card_ker, Fintype.card_congr (vectorDualEquiv K H.ker), Nat.mul_comm]
    exact (card_linear_zero (scalarRestriction H z) onto).symm
  have hD : D.card = Fintype.card W - 1 := by
    rw [show D = univ.erase (0 : Module.Dual K W) from rfl,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_congr (vectorDualEquiv K W).symm]
  calc
    _ = (univ.filter (fun A : V →ₗ[K] W => ¬ Full H A)).card * (fiber H x).card := by
      rw [← Fintype.card_subtype_compl (Full H : (V →ₗ[K] W) → Prop),
          Fintype.card_subtype]
    _ ≤ (∑ z ∈ D, (miss z).card) * (fiber H x).card :=
      Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ _z ∈ D, Fintype.card (V →ₗ[K] W) := by
      rw [sum_mul]
      exact sum_congr rfl mass
    _ = _ := by simp [hD]

/-- The uniform full-rank probability is bounded using the actual fiber. -/
theorem full_fraction_lower (H : V →ₗ[K] Y) (x : V) (W : Type)
    [AddCommGroup W] [Module K W] [Fintype W]
    [Fintype (V →ₗ[K] W)] [Fintype (GoodMaps H W)] :
    1 - ((Fintype.card W : ℝ) - 1) / (fiber H x).card ≤
      (Fintype.card (GoodMaps H W) : ℝ) / Fintype.card (V →ₗ[K] W) := by
  have hsub : Fintype.card (GoodMaps H W) ≤ Fintype.card (V →ₗ[K] W) :=
    Fintype.card_subtype_le _
  have hw : 1 ≤ Fintype.card W := Fintype.card_pos
  have hd : 0 < (Fintype.card (V →ₗ[K] W) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hf : 0 < (fiber H x).card := card_pos.mpr ⟨x, mem_fiber.mpr rfl⟩
  have hn : 0 < ((fiber H x).card : ℝ) := by exact_mod_cast hf
  have hc := (Nat.cast_le (α := ℝ)).mpr (bad_card_mul H x W)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_sub hw, Nat.cast_one] at hc
  field_simp
  nlinarith only [hc]

/-- Pass from the actual fiber to a flag-independent lower bound n. -/
theorem full_fraction_of_lower (H : V →ₗ[K] Y) (x : V) (W : Type)
    [AddCommGroup W] [Module K W] [Fintype W]
    [Fintype (V →ₗ[K] W)] [Fintype (GoodMaps H W)]
    {n : ℕ} (hn : 0 < n) (bound : n ≤ (fiber H x).card) :
    1 - ((Fintype.card W : ℝ) - 1) / n ≤
      (Fintype.card (GoodMaps H W) : ℝ) / Fintype.card (V →ₗ[K] W) := by
  refine le_trans (sub_le_sub le_rfl ?_) (full_fraction_lower H x W)
  have hw : 1 ≤ Fintype.card W := Fintype.card_pos
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hw))
    (by exact_mod_cast hn) (by exact_mod_cast bound)

/-- Full rank on the kernel is possible even when the size inequality is tight. -/
theorem good_nonempty (H : V →ₗ[K] Y) (x : V) (W : Type)
    [AddCommGroup W] [Module K W] [Fintype W]
    (hw : Fintype.card W ≤ (fiber H x).card) : Nonempty (GoodMaps H W) := by
  letI := mapFintype K V W
  letI := goodFintype H W
  have hp : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < 1 - ((Fintype.card W : ℝ) - 1) / Fintype.card W := by
    rw [sub_pos, div_lt_one hp]
    exact sub_lt_self _ zero_lt_one
  have hfrac := hpos.trans_le (full_fraction_of_lower H x W Fintype.card_pos hw)
  have hd : 0 < (Fintype.card (V →ₗ[K] W) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [lt_div_iff₀ hd, zero_mul] at hfrac
  exact Fintype.card_pos_iff.mp (by exact_mod_cast hfrac)

#print axioms bad_card_mul
#print axioms full_fraction_lower
#print axioms full_fraction_of_lower
#print axioms good_nonempty

end MIPStar.Connes.Dinur.BridgeFiber
