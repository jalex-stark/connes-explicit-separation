import Connes.Phase3Small.Turn

namespace MIPStar.Connes.Phase3Small.Turn
open Square Matrix AltPort
open Win (sign)
open Wide (lo hi)
open Nine (times factor)
open Shift (start cell)
open Flow (base cut factor_small)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε} (zG : Gauge g A B C)
include zG

theorem setup (j : J) (b : I) :
    ∃ v : U k, Square.Close (A+2*B) (base g j b * v.val)
      ((factor/2) • (base g j b + pm (sign b 1) • (base g j b * ((g.q j).row 1).val))) := by
  let p := lo j b
  let q := hi j b
  refine ⟨create (g.q j) b * erase (g.q (sep p q)) (chosenB p q),?_⟩
  change size (base g j b * ((create (g.q j) b).val * (erase _ _).val) - _) ≤ _
  rw [← Matrix.mul_assoc,create_val,erase_val,formula]
  apply (size_sub_le _ _).trans
  rw [size,size,rectHSNorm_smul,rectHSNorm_smul,Complex.norm_I,pm_norm,one_mul,one_mul]
  have a := (zG.W_keep p q).symm
  have e := zG.escapes j b
  rw [Square.Close,sub_zero] at e
  exact (add_le_add a e).trans (by linarith)

theorem prepare (j : J) (b : I) :
    ∃ v : U k, Square.Close (A+(2+283/200)*B) (base g j b * v.val)
      (factor • (base g j b * cell g j b)) := by
  obtain ⟨v,h⟩ := setup zG j b
  have t := times (zG.main_term j b) (factor/2)
  rw [smul_smul,show factor/2 * 2 = factor by ring,norm_div,Complex.norm_ofNat] at t
  refine ⟨v,(h.trans t.symm).mono ?_⟩
  linarith only [mul_le_mul_of_nonneg_right factor_small zG.b]

theorem bob (j : J) (b : I) :
    ∃ v : U k, Square.Close (2*A+(2+283/200)*B) (start g * v.val)
      (factor • L (g.F (lo j b)) (base g j b * cell g j b)) := by
  obtain ⟨v,h⟩ := prepare zG j b
  have p := (Square.Close.symm (zG.to_zero (lo j b))).right v
  have q := h.left (g.F (lo j b))
  rw [L,R,Matrix.mul_assoc (g.F _).val] at p
  rw [Matrix.mul_smul] at q
  refine ⟨g.B (lo j b)*v,?_⟩
  change Square.Close _ (R (g.B (lo j b)*v) (start g)) _
  rw [R_mul]
  exact (p.trans q).mono (by linarith)

#print axioms bob
end
end MIPStar.Connes.Phase3Small.Turn
