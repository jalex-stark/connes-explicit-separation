module

public import Connes.CrownTwirl

@[expose] public section
/-! FINITE2 §2. Distance and residual estimates after averaging the rotation. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis ConnesSeven

noncomputable section
variable {d : ℕ} (r : UnitaryMatrix d) {X Y : CMatrix d}

theorem rotate_hs (X : CMatrix d) : hsNorm (rotateMap r X) ≤ hsNorm X := by
  rw [rotate_eq, hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  linarith only [hsNorm_add_le (X+act r X) (act r⁻¹ X),hsNorm_add_le X (act r X),
    act_norm r X,act_norm r⁻¹ X]

theorem rotate_dist (X Y : CMatrix d) :
    hsNorm (X - rotateMap r Y) ≤ disp r X + hsNorm (X - Y) := by
  apply (triangle _ (rotateMap r X) _).trans
  rw [← map_sub]
  apply add_le_add _ (rotate_hs _ _)
  rw [hsNorm_sub_comm, rotate_eq, show (1/3 : ℝ) • (X + act r X + act r⁻¹ X) - X =
    (1/3 : ℝ) • ((act r X-X)+(act r⁻¹ X-X)) by module, hs_scale,
    abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  have u := hsNorm_add_le (act r X-X) (act r⁻¹ X-X)
  have v := disp_inv r X
  unfold disp at v ⊢
  linarith only [u,v,hsNorm_nonneg (act r X-X)]

theorem disp_rotate {s : ℝ} (z : UnitaryMatrix d)
    (a : disp z X ≤ s) (b : disp (ad r z) X ≤ s) (c : disp (ad r⁻¹ z) X ≤ s) :
    disp z (rotateMap r X) ≤ s := by
  rw [← disp_ad] at b c
  rw [inv_inv] at c
  unfold disp at *
  rw [rotate_eq, act_scale, map_add, map_add, ← smul_sub, add_sub_add_comm,
    add_sub_add_comm (act z X), hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  have h := hsNorm_add_le (act z X-X) (act z (act r X)-act r X)
  have k := hsNorm_add_le ((act z X-X)+(act z (act r X)-act r X))
    (act z (act r⁻¹ X)-act r⁻¹ X)
  linarith only [h,k,a,b,c]

theorem rotate_fixed {δ : ℝ} (g : Near δ (r^3) 1) (hx : matrixOpNorm X ≤ 1) :
    disp r (rotateMap r X) ≤ 2*δ := by
  have m := g.right r⁻¹
  rw [show r^3*r⁻¹ = r*r by rw [pow_succ, mul_inv_cancel_right, pow_two], one_mul] at m
  have l : act r (act r⁻¹ X) = X := by
    simpa only [inv_inv] using matrixUnitaryConjugation_inv r⁻¹ X
  rw [disp, rotate_eq, act_scale, map_add, map_add, l, ← act_mul, ← smul_sub,
    show act r X + act (r*r) X + X - (X + act r X + act r⁻¹ X) =
      act (r*r) X - act r⁻¹ X by abel, hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  linarith only [m.action hx,g.pos]

namespace Base

variable {B : Base d} {δ s : ℝ}

/-- The four remaining positions of G. -/
def Other (B : Base d) (X : CMatrix d) (s : ℝ) :=
  disp B.r X ≤ s ∧ disp B.t X ≤ s ∧ disp B.u X ≤ s ∧ disp B.v X ≤ s

/-- The three shear displacements do not grow appreciably upon averaging. -/
theorem Inputs.averaged (g : B.Inputs δ) (hx : matrixOpNorm X ≤ 1)
    (ht : disp B.t X ≤ s) (hu : disp B.u X ≤ s) (hv : disp B.v X ≤ s) :
    B.Other (rotateMap B.r X) (s+4*δ) := by
  have a := (disp_pos _ _).trans ht
  have n := g.pos
  have pu : disp (ad B.r B.u) X ≤ s+4*δ := by
    linarith only [g.turn_u.disp hx,hv]
  have pv : disp (ad B.r⁻¹ B.v) X ≤ s+4*δ := by
    linarith only [g.back_v.disp hx,hu]
  have a1 : disp B.t X ≤ s+4*δ := by linarith
  have a2 : disp B.u X ≤ s+4*δ := by linarith
  have a3 : disp B.v X ≤ s+4*δ := by linarith
  refine ⟨(rotate_fixed _ g.cycle hx).trans (by linarith),disp_rotate _ _ a1 a2 a3,
    disp_rotate _ _ a2 pu ?_,disp_rotate _ _ a3 ?_ pv⟩
  · rw [u, ad_cancel']; exact a1
  · rw [v, ad_cancel]; exact a1

#print axioms Inputs.averaged
#print axioms rotate_dist

end Base
end
end MIPStar.Connes.Crown
