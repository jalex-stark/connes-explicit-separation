import Connes.Phase3Obstruction.AtlasTransfer
import Deprecated.Connes.Phase3Obstruction.AtlasWalk

/-! Declarations formerly in `Connes.Phase3Obstruction.AtlasTransfer` that no main theorem uses. -/

/-! Lift the two slides to an actual ordered pair as in ModelTransfer.
The price of replacing the nominal letter is independent of the two
commutation tolerances. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

variable {r l m z : UnitaryMatrix d} {μ δ ε : ℝ}
open Model (powerChange conjugateMul)

def delta (a b v h o : ℝ) (n j k : F) :=
  (if n.val ≤ 9 then (1:ℝ) else -1) * (bank a b v h o j k-bank a b v h o j (k-n*j))

namespace Section
variable (p : Section D x y a b v h o)
include p

theorem forward (n i j k : F) :
    WeightedNear D (roll a b v h o j*arc n+o+36*v+delta a b v h o n j k) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (axis b v h o*arc n+o+36*v) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have u := walk p n.val i j k
    rw [ZMod.natCast_zmod_val] at u
    rw [arc,min_eq_left (by omega),delta,if_pos hn]
    exact ⟨u.1.mono (by linarith only [p.ox.pos,p.hv]),u.2.mono (by linarith only [p.ox.pos,p.hv])⟩
  have f := (walk p (-n).val (i+n) j (k-n*j)).1.symm.right (x^(-n).val)⁻¹
  have g := (walk p (-n).val i (j+n) k).2.symm.right (y^(-n).val)⁻¹
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, neg_mul, sub_neg_eq_add, sub_add_cancel,
    mul_inv_cancel_right,disp_inv] at f
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, mul_inv_cancel_right, disp_inv] at g
  have neg : (-n).val = 19-n.val := by
    rw [ZMod.neg_val,if_neg (by intro h; subst n; norm_num at hn)]
  rw [arc,min_eq_right (by omega),← neg,delta,if_neg hn]
  exact ⟨(((complement p.ox n).left _).trans f).mono
      (by linarith only [disp_digit p.dx (-n),p.ox.pos,p.hv]),
    (((complement p.oy n).left _).trans g).mono
      (by linarith only [disp_digit p.dy (-n),p.ox.pos,p.hv])⟩

end Section

theorem copyForward (p : Replica D x y a b v h o μ δ) (dx : disp x D ≤ μ) (dy : disp y D ≤ μ)
    (n i j k : F) :
    WeightedNear D (roll a b v h o j*arc n+o+36*v+126*δ+1154*μ+delta a b v h o n j k)
      (section19 x y i j k*x^n.val) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (axis b v h o*arc n+o+36*v+126*δ+1154*μ)
      (section19 x y i j k*y^n.val) (section19 x y i (j+n) k) := by
  obtain ⟨r,l,m,f,g,t,w⟩ := p
  have s := f.forward n i j k
  have e : WeightedNear D (18*(δ+2*μ)) (x^n.val) (ad r (l^n.val)) := by
    rw [ad_pow]
    exact powerChange t dx n
  have e' : WeightedNear D (18*(δ+2*μ)) (y^n.val) (ad r (m^n.val)) := by
    rw [ad_pow,←w]
    exact (WeightedNear.refl _ _).mono (by linarith only [t.pos,g,disp_pos r D])
  exact ⟨(transfer dx dy t w g (disp_digit dx n) e s.1).mono (by linarith),
    (transfer dx dy t w g (disp_digit dy n) e' s.2).mono (by linarith)⟩

#print axioms copyForward
end
end MIPStar.Connes.Phase3Obstruction.Atlas
