import Connes.Dinur.BridgeFiber.Uniform

/-! Reordering uniform flags and conditional indices using only finite sums. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open Finset

variable {A B : Type} [Fintype A] [Fintype B]

theorem fair_prod (s : A × B) : fair (A × B) s = fair A s.1 * fair B s.2 := by
  simp [fair, Fintype.card_prod, mul_comm]

theorem split_product (f : A × B → ℝ) :
    (∑ s, fair (A × B) s * f s) =
      ∑ a, fair A a * ∑ b, fair B b * f (a, b) := by
  rw [Fintype.sum_prod_type]
  simp only [fair_prod, mul_assoc, mul_sum]

private theorem product_moment (a : A → ℝ) (b : B → ℝ) (c : ℝ) :
    (∑ s : A × B, fair (A × B) s * (a s.1 * (b s.2 * c))) =
      (∑ i, fair A i * a i) * ((∑ j, fair B j * b j) * c) := by
  rw [split_product (fun s : A × B => a s.1 * (b s.2 * c))]
  have inner (i : A) : (∑ j, fair B j * (a i * (b j * c))) =
      a i * ((∑ j, fair B j * b j) * c) := by
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [inner]
  conv_rhs => rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]

private theorem fixed_indices (baseA : H → I → I → ℝ) (baseB : G → J → J → ℝ)
    (ha : ∀ h i, (∑ a, fair I a * baseA h a i) = fair I i)
    (hb : ∀ g j, (∑ b, fair J b * baseB g b j) = fair J j)
    (z : (H × G) × I × J → I → J → ℝ) (i : I) (j : J) :
    (∑ f : (H × G) × I × J, fair ((H × G) × I × J) f *
      (baseA f.1.1 f.2.1 i * (baseB f.1.2 f.2.2 j * z (f.1, i, j) i j))) =
      fair I i * (fair J j * (∑ ω, fair (H × G) ω * z (ω, i, j) i j)) := by
  rw [split_product (fun f : (H × G) × I × J =>
    baseA f.1.1 f.2.1 i * (baseB f.1.2 f.2.2 j * z (f.1, i, j) i j))]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  have h := product_moment (fun a => baseA ω.1 a i) (fun b => baseB ω.2 b j) (z (ω, i, j) i j)
  rw [ha, hb] at h
  rw [h]
  ring

/-- Resample both indices on their fibers, then use support invariance to
replace both representatives. No positivity hypotheses or nonempty-type
instances are needed beyond the marginal identities. -/
theorem disintegrate_flags (baseA : H → I → I → ℝ) (baseB : G → J → J → ℝ)
    (ha : ∀ h i, (∑ a, fair I a * baseA h a i) = fair I i)
    (hb : ∀ g j, (∑ b, fair J b * baseB g b j) = fair J j)
    (z : (H × G) × I × J → I → J → ℝ)
    (hz : ∀ f i j, baseA f.1.1 f.2.1 i ≠ 0 → baseB f.1.2 f.2.2 j ≠ 0 →
      z f i j = z (f.1, i, j) i j) :
    (∑ f : (H × G) × I × J, fair ((H × G) × I × J) f *
      ∑ i, baseA f.1.1 f.2.1 i * ∑ j, baseB f.1.2 f.2.2 j * z f i j) =
      ∑ i, fair I i * ∑ j, fair J j * ∑ ω, fair (H × G) ω * z (ω, i, j) i j := by
  calc
    _ = ∑ i, ∑ j, ∑ f : (H × G) × I × J, fair ((H × G) × I × J) f *
          (baseA f.1.1 f.2.1 i * (baseB f.1.2 f.2.2 j * z f i j)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ j, ∑ f : (H × G) × I × J, fair ((H × G) × I × J) f *
          (baseA f.1.1 f.2.1 i * (baseB f.1.2 f.2.2 j * z (f.1, i, j) i j)) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun f _ => ?_
      by_cases ha' : baseA f.1.1 f.2.1 i = 0
      · simp [ha']
      by_cases hb' : baseB f.1.2 f.2.2 j = 0
      · simp [hb']
      rw [hz f i j ha' hb']
    _ = _ := by simp_rw [fixed_indices baseA baseB ha hb z, mul_sum]

#print axioms fair_prod
#print axioms split_product
#print axioms disintegrate_flags

end MIPStar.Connes.Dinur.BridgeFiber
