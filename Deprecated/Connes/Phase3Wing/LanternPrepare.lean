import Connes.Phase3Wing.LanternPrepare
import Deprecated.Connes.Phase3Small.GrainGauge

/-! Declarations formerly in `Connes.Phase3Wing.LanternPrepare` that no main theorem uses. -/

/-! Combine the two orthogonal errors of the selector before the triangle inequality. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small
open Win (sign)
open Wide (lo hi ne backjump)
open Nine (factor times)
open Phase3Small.Flow (base cut factor_small)
open Phase3Small.Shift (start cell middle)
open Phase3Small.Turn (create erase create_val erase_val formula)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    {r : Gauge g A B C} (ok : Fine r)

include ok

theorem setup (j : J) (b : I) :
    ∃ v : U k, Square.Close (lane r j+tip r (sep (lo j b) (hi j b))) (base g j b * v.val)
      ((factor/2) • (base g j b + pm (sign b 1) • (base g j b * ((g.q j).row 1).val))) := by
  let p := lo j b
  let q := hi j b
  refine ⟨create (g.q j) b * erase (g.q (sep p q)) (chosenB p q),?_⟩
  change size (base g j b * ((create (g.q j) b).val * (erase _ _).val) - _) ≤ _
  rw [← Matrix.mul_assoc,create_val,erase_val,formula]
  let X := g.atC p
  let Y := (g.u 1 j).val * g.atC q
  let W := g.W p q
  let Z := Complex.I • (X*W-X)
  have u := (Square.Close.symm (relay r 1 (by decide) j (hi j b))).rproj (g.Wproj p q)
  rw [R,← g.B_move,middle,L,backjump] at u
  have v := (u.pm (sign b 1)).symm
  have e : Square.Close (lane r j)
      (Z - pm (sign b 1) • (base g j b * ((g.q j).row 1).val * cut g j b))
      (Z - pm (sign b 1) • (Y*W)) := by
    rw [Square.Close,sub_sub_sub_cancel_left]
    exact v
  have f : size (Z - pm (sign b 1) • (Y*W)) ≤ tip r (sep p q) := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (tip_pos _ _)).mp
    rw [orth_right W (g.Wproj _ _) X Y _ (pm_norm _)]
    rw [show size (Y*W) = size (g.atC q*W) by
      rw [show Y*W = (g.u 1 j).val*(g.atC q*W) from Matrix.mul_assoc _ _ _,
        size,size,rectHSNorm_unitary_mul]]
    exact disjoint ok _ _ (ne j b)
  exact e.bound.trans ((add_le_add_left f _).trans_eq (add_comm _ _))

theorem prepare (j : J) (b : I) :
    ∃ v : U k, Square.Close (prep r j b) (base g j b * v.val)
      (factor • (base g j b * cell g j b)) := by
  obtain ⟨v,h⟩ := setup ok j b
  have t := times (main_term ok j b) (factor/2)
  rw [smul_smul,show factor/2 * 2 = factor by ring,norm_div,Complex.norm_ofNat] at t
  refine ⟨v,(h.trans t.symm).mono ?_⟩
  unfold prep
  linarith only [mul_le_mul_of_nonneg_right factor_small (tip_pos r j)]

end
end MIPStar.Connes.Phase3Wing.Lantern
