import Connes.Phase3Wing.RayGate

namespace MIPStar.Connes.Phase3Wing.Ray
open Square Matrix AltPort Phase3Small Lantern
open Win (sign colsign gray)
open Wide (lo hi holds)
open Nine (factor times)
open Phase3Small.Flow (base cut target factor_small)
open Phase3Small.Shift (start cell)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C)

def short (j : J) (b : I) := remFee r j b + 2*lane r j
def narrow (j : J) (b : I) := 2*remFee r j b + 2*lane r j + (283/200)*tip r j

theorem side_cell (g : Snap T ε) (j : J) (a b : I) (h : sign a j = colsign b j 1) :
    target g 1 a * ((2:ℂ) • (base g j b * cell g j b) -
      (g.atC (lo j b) + g.atC (hi j b))*cell g j b) =
      target g 1 a * (delta g j b * cell g j b) := by
  have w : target g 1 a * (g.u 1 j).val = pm (sign b 1) • target g 1 a := by
    rw [← (by decide : ∀ b j, colsign b j 1 = sign b 1) b j,← h]
    exact (g.p 1).at_left _ _
  rw [delta_cell,side,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul (target g 1 a) (pm _),
    ← Matrix.mul_assoc (target g 1 a) ((g.u 1 j).val * _),
    ← Matrix.mul_assoc (target g 1 a) (g.u 1 j).val,w,Matrix.smul_mul,Matrix.smul_mul,
    smul_smul,pm_sq,one_smul,two_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,base,
    ← Matrix.mul_assoc (target g 1 a) (g.atC (hi j b))]
  abel

variable {r} (ok : Fine r)
include ok

theorem default_move (j : J) (b : I) :
    Square.Close (prep r j b) (base g j b * (gate g j b).val)
      (factor • (base g j b * cell g j b)) := by
  have k : Square.Close (lane r j) 0 (delta g j b) :=
    Square.Close.symm (by simpa only [Square.Close,sub_zero] using delta_le r j b)
  have z := k.rproj (g.Wproj (lo j b) (hi j b))
  rw [Matrix.zero_mul] at z
  have f : Square.Close (lane r j)
      (factor • (base g j b * cell g j b) - delta g j b*cut g j b)
      (factor • (base g j b * cell g j b)) := by
    rw [Square.Close,sub_right_comm,sub_self]
    exact z
  exact ((stripped ok _ _).trans f).mono (by unfold prep remFee; linarith)

theorem cross (j : J) (b : I) :
    Square.Close (short r j b) (base g j b * (gate g j b).val)
      (factor • (pm (sign b 1) • (side g j b * cell g j b))) := by
  unfold short
  refine (stripped ok j b).trans ?_
  rw [Square.Close,sub_right_comm,← smul_sub,← delta_cell]
  exact (single (g.Wproj _ _) ((g.q j).proj b) (delta g j b)).trans
    (mul_le_mul_of_nonneg_left (delta_le r _ _) (by norm_num))

theorem paired (j : J) (a b : I) (h : sign a j = colsign b j 1) :
    Square.Close (narrow r j b)
      ((2:ℂ) • (target g 1 a * (base g j b * (gate g j b).val)))
      (factor • (target g 1 a * T * cell g j b)) := by
  let P := target g 1 a
  have u := times ((stripped ok j b).lproj ((g.p 1).proj a)) 2
  rw [Complex.norm_ofNat] at u
  have d : Square.Close (2*lane r j)
      (factor • (delta g j b * cell g j b)) ((2:ℂ) • (delta g j b * cut g j b)) :=
    (twice (g.Wproj _ _) ((g.q j).proj b) (delta g j b)).trans
      (mul_le_mul_of_nonneg_left (delta_le r _ _) (by norm_num))
  have a₁ := d.lproj ((g.p 1).proj a)
  have f : Square.Close (2*lane r j)
      ((2:ℂ) • (P * (factor • (base g j b * cell g j b) - delta g j b * cut g j b)))
      (factor • (P * ((g.atC (lo j b)+g.atC (hi j b))*cell g j b))) := by
    rw [Square.Close,Matrix.mul_sub,Matrix.mul_smul,smul_sub,sub_right_comm,
      smul_comm (2:ℂ) factor,← smul_sub,← Matrix.mul_smul,← Matrix.mul_sub]
    dsimp only [P]
    rw [side_cell g j a b h,← Matrix.mul_smul (target g 1 a),← Matrix.mul_smul (target g 1 a)]
    exact a₁
  have y := times (((pair_band ok j b).rproj ((g.q j).proj b)).lproj ((g.p 1).proj a)) factor
  rw [Matrix.mul_assoc T,holds,← Matrix.mul_assoc _ T] at y
  exact ((u.trans f).trans y).mono (by
    unfold narrow
    linarith only [mul_le_mul_of_nonneg_right factor_small (tip_pos r j)])

#print axioms cross
#print axioms paired
end
end MIPStar.Connes.Phase3Wing.Ray
