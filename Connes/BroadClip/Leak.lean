module

public import Connes.Pulse.Profile

@[expose] public section
/-!
# Transport a quadratic test through the adjoint

The Kadison remainder and the squared change of the test cancel
inside their sum. The trace of that sum is twice the pairing cost.
This permits several cuts at moderate thresholds without losing
control of the final requirement on support.
-/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis Refine
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β K : ℝ}
  {c : Channel U β} {X R S : CMatrix d}

def PairBound (c : Channel U β) (K : ℝ) : Prop :=
  ∀ X : CMatrix d, (normalizedTrace (star X * (X-c.F X))).re ≤
    K*matrixCoordinateEnergy U X

def leak (R X : CMatrix d) := (normalizedTrace (R*R*X)).re

theorem leak_pos (hr : 0 ≤ R) (hx : 0 ≤ X) : 0 ≤ leak R X := by
  have hh := hr.isSelfAdjoint.sq_nonneg
  rw [sq] at hh
  exact (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hh hx)).1

theorem leak_mono (hr : 0 ≤ R) (h : X ≤ S) : leak R X ≤ leak R S := by
  have hh := hr.isSelfAdjoint.sq_nonneg
  rw [sq] at hh
  exact normalizedTrace_mul_re_mono hh h

theorem square (hr : 0 ≤ R) (hs : 0 ≤ S) :
    S*S ≤ (5/4:ℝ) • (R*R) + (5:ℝ) • ((S-R)*(S-R)) := by
  have hl : IsSelfAdjoint (R-(4:ℝ) • (S-R)) :=
    by rw [IsSelfAdjoint,star_sub,star_smul,star_trivial (4:ℝ),star_sub,hr.isSelfAdjoint.star_eq,
      hs.isSelfAdjoint.star_eq]
  have hn := smul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hl.sq_nonneg
  rw [← sub_nonneg]
  convert hn using 1
  simp only [sq,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
  module

theorem shift (f : PairBound c K) (hr : 0 ≤ R) (hx : 0 ≤ X) (hu : X ≤ 1) :
    leak R (c.F X) ≤ 5/4*leak R X + 10*K*matrixCoordinateEnergy U R := by
  let S := c.T R
  let D := c.T (R*R)-S*S
  let Y := (S-R)*(S-R)
  have hs : 0 ≤ S := c.pos' _ hr
  have hd : 0 ≤ D :=
    sub_nonneg.mpr ((Gauge.Preserves.mk c.unital' c.pos' c.trace').kadison hr.isSelfAdjoint)
  have hy : 0 ≤ Y := by
    rw [show Y = (S-R)^2 from (sq _).symm]
    exact (hs.isSelfAdjoint.sub hr.isSelfAdjoint).sq_nonneg
  have hh : c.T (R*R) ≤ (5/4:ℝ) • (R*R) + (5:ℝ) • (Y+D) := by
    have hD : D ≤ (5:ℝ) • D := by
      simpa only [one_smul] using smul_le_smul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 5) hd
    rw [smul_add,←add_assoc]
    have ha := add_le_add (square hr hs) hD
    rw [show S*S+D = c.T (R*R) from by unfold D; abel] at ha
    exact ha
  have ht := normalizedTrace_mul_re_mono hx hh
  rw [mul_add,mul_smul_comm,mul_smul_comm,normalizedTrace_add,Complex.add_re,
    normalizedTrace_real_smul,normalizedTrace_real_smul,normalizedTrace_mul_comm X (R*R),
    normalizedTrace_mul_comm X (Y+D),normalizedTrace_mul_comm X (c.T _),←c.pairing] at ht
  have hb := normalizedTrace_mul_re_mono (add_nonneg hy hd) hu
  rw [mul_one] at hb
  have hz := f R
  rw [hr.isSelfAdjoint.star_eq,mul_sub,normalizedTrace_sub,c.pairing] at hz
  have hA : Y+D = R*R - S*R - R*S + c.T (R*R) := by
    unfold Y D
    noncomm_ring
  have hm : (normalizedTrace (Y+D)).re = 2*((normalizedTrace (R*R)).re -
      (normalizedTrace (S*R)).re) := by
    rw [hA,normalizedTrace_add,c.trace',normalizedTrace_sub,normalizedTrace_sub,
      normalizedTrace_mul_comm R S,Complex.add_re,Complex.sub_re,Complex.sub_re]
    ring
  rw [hm] at hb
  rw [Complex.sub_re] at hz
  change _ - (normalizedTrace (S*R)).re ≤ _ at hz
  unfold leak
  linarith only [ht,hb,hz]

end
end MIPStar.Connes.BroadClip
