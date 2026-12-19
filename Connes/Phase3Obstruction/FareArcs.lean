import Connes.Phase3Obstruction.FareWalk

/-!
Averaging the shorter arc. The CarryWalk potential changes have
mean zero in the central digit, separately for each power. Thus
there is no cross term between the walk length and the potential.
-/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open ConnesSeven AltPort Crown Crown.Grid FiveSharp Weighted Accel Finset
open Skew (account spread)
set_option maxHeartbeats 930000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {x y : UnitaryMatrix d}

theorem forward (p : Model.Section D ε x y) (n i j k : F) :
    WeightedNear D ((roll j * arc n + 600 + Model.delta n j k)*ε) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D ((4590 * arc n + 600)*ε) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have u := walk p n.val i j k
    rw [ZMod.natCast_zmod_val] at u
    rw [arc,min_eq_left (by omega),Model.delta,if_pos hn]
    exact ⟨u.1.mono (by linarith only [p.pos]),u.2.mono (by linarith only [p.pos])⟩
  have a := (walk p (-n).val (i+n) j (k-n*j)).1.symm.right (x^(-n).val)⁻¹
  have b := (walk p (-n).val i (j+n) k).2.symm.right (y^(-n).val)⁻¹
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, neg_mul, sub_neg_eq_add, sub_add_cancel,
    mul_inv_cancel_right,disp_inv] at a
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, mul_inv_cancel_right, disp_inv] at b
  have neg : (-n).val = 19-n.val := by
    rw [ZMod.neg_val,if_neg (by intro h; subst n; norm_num at hn)]
  rw [arc,min_eq_right (by omega),← neg,Model.delta,if_neg hn]
  exact ⟨(((Carry.complement p.ox n).left _).trans a).mono
      (by linarith only [disp_digit p.dx (-n),p.pos]),
    (((Carry.complement p.oy n).left _).trans b).mono
      (by linarith only [disp_digit p.dy (-n),p.pos])⟩

theorem copyForward (h : Model.Replica D ε x y) (u : disp x D ≤ 7*ε) (v : disp y D ≤ 7*ε)
    (n i j k : F) :
    WeightedNear D ((roll j*arc n + 15400 + Model.delta n j k)*ε)
      (section19 x y i j k*x^n.val) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D ((4590*arc n + 15400)*ε)
      (section19 x y i j k*y^n.val) (section19 x y i (j+n) k) := by
  obtain ⟨r,a,b,p,m,t,w⟩ := h
  have s := forward p n i j k
  have e : WeightedNear D (1206*ε) (x^n.val) (ad r (a^n.val)) := by
    rw [ad_pow]
    exact (Model.powerChange t u n).mono (by linarith)
  have e' : WeightedNear D (1206*ε) (y^n.val) (ad r (b^n.val)) := by
    rw [ad_pow,←w]
    exact (WeightedNear.refl _ _).mono (by linarith only [p.pos])
  have j₁ : disp (x^n.val) D ≤ 126*ε := (disp_digit u n).trans_eq (by ring)
  have j₂ : disp (y^n.val) D ≤ 126*ε := (disp_digit v n).trans_eq (by ring)
  exact ⟨(Model.transfer u v t w m j₁ e s.1).mono (by linarith only [p.pos]),
    (Model.transfer u v t w m j₂ e' s.2).mono (by linarith only [p.pos])⟩

#print axioms copyForward
end
end MIPStar.Connes.Phase3Obstruction.Fare
