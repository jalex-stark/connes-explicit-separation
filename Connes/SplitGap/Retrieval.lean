module

public import Connes.FreshGap.Retrieval
public import Connes.OnePull.Stage

@[expose] public section
/-!
# Separate the variance from the compression error

Write J=FT for a channel F and its trace adjoint T, Z=JTʲ X and Y=PZP.
The comparison through the adjoint gives

    ‖X−JY‖₂² ≤ ‖X‖₂² − ‖JX‖₂² + ‖JX−Y‖₂².

The first difference is bounded by one variance plus an idempotence
error. In the last term JX−Z is controlled by idempotence alone.
Thus only the idempotence contribution shares a triangle bound with
the compression loss. All estimates are for positive inputs.
-/
namespace MIPStar.Connes.SplitGap
open ThomGame.Analysis Gauge
open Ramp (twice defect)
open OnePull (down)
open FreshGap (middle t_norm first_pair)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {X Y : CMatrix d} (c : Channel U β)

theorem contraction (j : ℕ) (hx : 0 ≤ X) :
    hsNorm (down c j X) ≤ hsNorm (c.T X) := by
  cases j with
  | zero => exact (forward c).hs (c.pos' _ hx).isSelfAdjoint
  | succ j => exact (OnePull.law c j).hs (c.pos' _ hx).isSelfAdjoint

theorem stationary [NeZero d] (j : ℕ) (hx : 0 ≤ X) :
    hsNorm (c.symm X-down c j X)^2 ≤
      2*(middle c X * hsNorm X) + 2*j*(defect c X * hsNorm X) := by
  have hu := pow_le_pow_left₀ (hsNorm_nonneg _) (contraction c j hx) 2
  rw [t_norm c hx] at hu
  have he : normalizedTrace (twice c X * X) = normalizedTrace (c.symm X * c.symm X) := by
    rw [twice,normalizedTrace_mul_comm _ X,c.symm_flip X (c.symm X)]
  have hl := FoldBack.pairing c (X:=X) j hx
  rw [OnePull.plain,c.symm_flip,normalizedTrace_mul_comm (down c j X),he,square (c.symm_pos hx).isSelfAdjoint] at hl
  have hf := first_pair c hx
  rw [he,square (c.symm_pos hx).isSelfAdjoint] at hf
  rw [hsNorm_sub_sq,(c.symm_pos hx).isSelfAdjoint.star_eq]
  linarith only [hl,hu,hf]

theorem separate [NeZero d] (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    hsNorm (X-c.symm Y)^2 ≤ c.variance X + 2*(middle c X * hsNorm X) +
      hsNorm (c.symm X-Y)^2 := by
  have hf := first_pair c hx
  rw [twice,normalizedTrace_mul_comm _ X,c.symm_flip X (c.symm X),
    square (c.symm_pos hx).isSelfAdjoint] at hf
  have hk := pow_le_pow_left₀ (hsNorm_nonneg _) ((symmetric c).hs hy.isSelfAdjoint) 2
  rw [hsNorm_sub_sq,hsNorm_sub_sq,hx.isSelfAdjoint.star_eq,
    (c.symm_pos hx).isSelfAdjoint.star_eq,Channel.variance,square hx.isSelfAdjoint,c.symm_flip X Y,normalizedTrace_mul_comm Y (c.symm X)]
  linarith only [hf,hk]

theorem retrieval [NeZero d] (j : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) {D : ℝ}
    (hc : hsNorm (down c j X-Y) ≤ D * hsNorm X) :
    hsNorm (X-c.symm Y)^2 ≤ c.variance X + 8*(middle c X * hsNorm X) +
      6*j*(defect c X * hsNorm X) + 3/2*D^2*hsNorm X^2 := by
  have ht := hsNorm_add_le (c.symm X-down c j X) (down c j X-Y)
  rw [sub_add_sub_cancel] at ht
  have hh := pow_le_pow_left₀ (hsNorm_nonneg _) (ht.trans (add_le_add le_rfl hc)) 2
  linarith only [separate c hx hy,stationary c j hx,hh,
    sq_nonneg (2*hsNorm (c.symm X-down c j X)-D*hsNorm X)]

def Before (j : ℕ) (D : ℝ) (P : Fin n → CMatrix d)
    (f : Fin n → CMatrix d →ₗ[ℂ] CMatrix d) : Prop :=
  ∀ i X, 0 ≤ X → X ≤ P i → hsNorm (down c j X-f i X) ≤ D * hsNorm X

theorem before {j : ℕ} {D M γ e : ℝ} {s : Aperture.Seed c n γ 3}
    (r : OnePull.Stage s j M e) (hg : 0 < γ) (hd : 0 ≤ D) (hm : 4*M ≤ D^2) :
    Before c j D (r.column hg).P (r.column hg).back :=
  fun i _ hx hs => OnePull.compressed (s.proj i) (r.proj i) (r.propagated i) hd hm hx hs

end MIPStar.Connes.SplitGap
