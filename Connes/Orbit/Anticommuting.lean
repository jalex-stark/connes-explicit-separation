import Connes.MatrixSupport.Trace
import Connes.WordPush.Blend
import Connes.Relax.Shift

/-!
# The marked tolerance for the obstruction

When u and v almost anticommute, conjugating v by u shows that the
two distances from u to v and to −v almost coincide. The parallelogram
identity forces both to be near √2. The negative relation is used in
the original dimension only.
-/
namespace MIPStar.Connes.Orbit
open MIPStar.Connes.MatrixSupport

open Crown AltPort ConnesSeven Matrix
open Relax (pad pad_range pad_dist_sq)
noncomputable section

variable {d : ℕ} [NeZero d] {η : ℝ} {u v : UnitaryMatrix d}

theorem opposite (u v : UnitaryMatrix d) :
    unitaryDist v u ^ 2 + unitaryDist ((-1)*v) u ^ 2 = 4 := by
  change hsNorm (v.val-u.val)^2 + hsNorm ((-1)*v.val-u.val)^2 = 4
  have k : (metric d).dot u.val (-v.val) = -(metric d).dot u.val v.val := by
    rw [← neg_one_smul ℝ v.val,(metric d).scale',neg_one_mul]
  rw [neg_one_mul,WordPush.square,WordPush.square,k,hsNorm_neg,hsNorm_unitary,hsNorm_unitary]
  norm_num

theorem far (g : Near η (ck u v) (-1)) (he : η ≤ tiny 15) (h : Near (141/100) u v) :
    False := by
  have a := g.right v
  rw [show ck u v * v = ad u v by unfold ad ck; group] at a
  have b := h.symm.conj u
  rw [show ad u u = u by unfold ad; group] at b
  have i := pow_le_pow_left₀ (unitaryDist_nonneg _ _) h.symm 2
  have j := pow_le_pow_left₀ (unitaryDist_nonneg _ _)
    ((a.symm.trans b).mono (add_le_add he le_rfl)) 2
  unfold tiny at j
  linarith only [i,j,opposite u v]

theorem unpad (h : Near (7/5) (pad d u) (pad d v)) : Near (141/100) u v := by
  have m := pow_le_pow_left₀ (unitaryDist_nonneg _ _) h 2
  rw [pad_dist_sq] at m
  apply (sq_le_sq₀ (unitaryDist_nonneg _ _) (by norm_num : (0:ℝ) ≤ 141/100)).mp
  linarith only [m,mul_le_mul_of_nonneg_right (Relax.pad_range (d := d)).1
    (sq_nonneg (unitaryDist u v))]

end
end MIPStar.Connes.Orbit
