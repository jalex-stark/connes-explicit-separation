module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination

/-! A dominated functional majorizing prescribed lower bounds. -/

@[expose] public section
namespace MIPStar.Connes.Charge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b : ℝ}

theorem wedge (hb : 0 ≤ b) :
    Convex ℝ {z : V × ℝ | b * ‖z.1‖ < z.2} := by
  rintro x hx y hy a c ha hc h
  change b * ‖x.1‖ < x.2 at hx
  change b * ‖y.1‖ < y.2 at hy
  change b * ‖a • x.1 + c • y.1‖ < a * x.2 + c * y.2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) hb) ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hc]
  rcases ha.eq_or_lt with h0|ha'
  · subst a
    simp only [zero_add] at h
    subst c
    simpa only [zero_mul,zero_add,one_mul] using hy
  linarith only [mul_lt_mul_of_pos_left hx ha',mul_le_mul_of_nonneg_left hy.le hc]

theorem majorize (hb : 0 ≤ b) (S : Set (V × ℝ)) (hz : (0,0) ∈ S)
    (h : ∀ z ∈ convexHull ℝ S, z.2 ≤ b * ‖z.1‖) :
    ∃ g : V →ₗ[ℝ] ℝ, (∀ X, g X ≤ b * ‖X‖) ∧ ∀ z ∈ S, z.2 ≤ g z.1 := by
  obtain ⟨f,u,hs,ht⟩ := geometric_hahn_banach_open (wedge (V := V) hb)
    (isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd)
    (convex_convexHull ℝ S) (Set.disjoint_left.mpr fun z h₁ h₂ => (h z h₂).not_gt h₁)
  have hu : u ≤ 0 := (ht _ (subset_convexHull ℝ S hz)).trans_eq (map_zero f)
  have hf (r : ℝ) : f (0,r) = r*f (0,1) := by
    simpa using f.map_smul r (0,1)
  have hs₁ : f (0,1) < u := hs _ (show b * ‖(0:V)‖ < 1 by simp)
  let c := -f (0,1)
  have hc : 0 < c := neg_pos.mpr (hs₁.trans_le hu)
  have hu' : 0 ≤ u := by
    by_contra! hneg
    have hq := hs (0,u/f (0,1)) (show b * ‖(0:V)‖ < u/f (0,1) by
      simpa using div_pos_of_neg_of_neg hneg (hs₁.trans hneg))
    rw [hf,div_mul_cancel₀ _ (hs₁.trans hneg).ne] at hq
    exact hq.false
  let g : V →ₗ[ℝ] ℝ := c⁻¹ • (f.toLinearMap.comp (LinearMap.inl ℝ V ℝ))
  have he (X : V) (r : ℝ) : f (X,r) = c * (g X - r) := by
    have ha : f (X,r) = f (X,0) + r*f (0,1) := by
      rw [←hf,←map_add]
      simp
    change f (X,r) = c * (c⁻¹ * f (X,0) - r)
    rw [ha,mul_sub,mul_inv_cancel_left₀ hc.ne']
    unfold c
    ring
  refine ⟨g,?_,?_⟩
  · intro X
    by_contra! hx
    have hz := hs (X,g X) hx
    rw [he,sub_self,mul_zero] at hz
    exact hz.not_ge hu
  · rintro ⟨X,r⟩ hx
    have hq := hu'.trans (ht _ (subset_convexHull ℝ S hx))
    rw [he] at hq
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hq hc)

end MIPStar.Connes.Charge
