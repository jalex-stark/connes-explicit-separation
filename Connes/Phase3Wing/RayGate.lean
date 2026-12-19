import Connes.Phase3Wing.RayNorm

/-! Isolate the relay discrepancy instead of summing it with the
remaining selector errors. It will reappear with the opposite sign. -/
namespace MIPStar.Connes.Phase3Wing.Ray
open Square Matrix AltPort Phase3Small Lantern
open Win (sign gray)
open Wide (lo hi ne backjump)
open Nine (factor times)
open Phase3Small.Flow (base cut target factor_small)
open Phase3Small.Shift (start cell middle)
open Phase3Small.Turn (create erase create_val erase_val formula)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C)

def gate (g : Snap T ε) (j : J) (b : I) :=
  create (g.q j) b * erase (g.q (sep (lo j b) (hi j b))) (chosenB (lo j b) (hi j b))

def side (g : Snap T ε) (j : J) (b : I) := (g.u 1 j).val * g.atC (hi j b)
def delta (g : Snap T ε) (j : J) (b : I) := pm (sign b 1) •
    (base g j b * ((g.q j).row 1).val - side g j b)
def remFee (j : J) (b : I) := tip r (sep (lo j b) (hi j b)) + (283/200)*tip r j

theorem delta_le (j : J) (b : I) : size (delta g j b) ≤ lane r j := by
  have u := Square.Close.symm (relay r 1 (by decide) j (hi j b))
  rw [R,← g.B_move,middle,L,backjump] at u
  rw [delta,size,rectHSNorm_smul,pm_norm,one_mul]
  exact u

theorem delta_cell (g : Snap T ε) (j : J) (b : I) :
    delta g j b * cell g j b =
      base g j b * cell g j b - pm (sign b 1) • (side g j b * cell g j b) := by
  have s : ((g.q j).row 1).val * (g.q j).P b = pm (sign b 1) • (g.q j).P b :=
    (g.q j).at_right _ _
  rw [delta,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc (base g j b),
    cell,s,Matrix.mul_smul,smul_sub,smul_smul,pm_sq,one_smul]

variable {r} (ok : Fine r)
include ok

theorem part (j : J) (b : I) :
    Square.Close (tip r (sep (lo j b) (hi j b))) (base g j b * (gate g j b).val)
      ((factor/2) • (base g j b + pm (sign b 1) • (base g j b * ((g.q j).row 1).val))
        - delta g j b * cut g j b) := by
  let p := lo j b
  let q := hi j b
  let W := g.W p q
  have f : size (Complex.I • (g.atC p*W-g.atC p) - pm (sign b 1) • (side g j b*W)) ≤
      tip r (sep p q) := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (tip_pos _ _)).mp
    rw [orth_right W (g.Wproj _ _) (g.atC p) (side g j b) _ (pm_norm _)]
    rw [show size (side g j b*W) = size (g.atC q*W) by
      rw [side,Matrix.mul_assoc,size,size,rectHSNorm_unitary_mul]]
    exact disjoint ok _ _ (ne j b)
  change size (base g j b * ((create (g.q j) b).val * (erase _ _).val) - _) ≤ _
  rw [← Matrix.mul_assoc,create_val,erase_val,sub_sub_eq_add_sub,add_sub_right_comm,formula]
  rw [delta,Matrix.smul_mul,Matrix.sub_mul,smul_sub (pm _),cut,Snap.W,sub_add_sub_cancel]
  exact f

theorem stripped (j : J) (b : I) :
    Square.Close (remFee r j b) (base g j b * (gate g j b).val)
      (factor • (base g j b * cell g j b) - delta g j b * cut g j b) := by
  have t := times (main_term ok j b) (factor/2)
  rw [smul_smul,show factor/2 * 2 = factor by ring,norm_div,Complex.norm_ofNat] at t
  unfold remFee
  refine Square.Close.trans (part ok j b) ?_
  rw [Square.Close,sub_sub_sub_cancel_right]
  exact (Square.Close.symm t).mono (by linarith only [mul_le_mul_of_nonneg_right factor_small (tip_pos r j)])

#print axioms delta_cell
#print axioms stripped
end
end MIPStar.Connes.Phase3Wing.Ray
