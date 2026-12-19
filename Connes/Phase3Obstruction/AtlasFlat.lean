import Connes.Phase3Obstruction.AtlasReplica

/-! Follow the short-arc argument in FareFlat and Flat, paying the
actual flat commutator price and retaining the transverse digit. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

def flatStep (e μ : ℝ) (j : F) := (e+6*μ)*j.val+2*μ
def flatBase (e μ o : ℝ) := 36*e+144*μ+2*o

variable {μ e : ℝ} (dx : disp x D ≤ μ) (dy : disp y D ≤ μ)
  (ox : WeightedNear D o (x^19) 1) (oy : WeightedNear D o (y^19) 1)
  (f : WeightedNear D e (ck x y) 1)

include f in
theorem drop (i j k : F) :
    WeightedNear D (18*e) (section19 x y i j k) (x^i.val*y^j.val) := by
  have w := (dropDigit f k.val).left (x^i.val*y^j.val)
  rw [mul_one] at w
  exact w.mono (mul_le_mul_of_nonneg_right (Residue.val_bound k) f.pos)

include f dx dy

theorem commuteFlat (n j : F) :
    WeightedNear D (flatStep e μ j*n.val) (y^j.val*x^n.val) (x^n.val*y^j.val) := by
  have t : WeightedNear D (e+4*μ) (y*x) (x*y) :=
    f.ck_one.symm.mono (by linarith only [disp_mul y x D,dx,dy])
  have l := commuteDigit t j.val
  apply (commuteDigit l.symm n.val).symm.mono
  unfold flatStep
  rw [mul_comm _ (n.val:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left dy (Nat.cast_nonneg (α:=ℝ) j.val),dx]

include ox in
theorem direct (n i j k : F) :
    WeightedNear D (flatStep e μ j*n.val+36*e+72*μ+o) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) := by
  have g := drop f i j k
  have t := (commuteFlat dx dy f n j).left (x^i.val)
  rw [← mul_assoc (x^i.val),← mul_assoc (x^i.val)] at t
  have w := (ox.add_exponents i n).right (y^j.val)
  apply ((((g.right _).trans t).trans w).trans (drop f (i+n) j (k-n*j)).symm).mono
  linarith only [disp_digit dx n,disp_digit dy j]

include ox oy
theorem flatForward (n i j k : F) :
    WeightedNear D (flatStep e μ j*arc n+36*e+108*μ+2*o) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (36*e+108*μ+2*o) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  constructor
  · by_cases hn : n.val ≤ 9
    · rw [arc,min_eq_left (by omega)]
      exact (direct dx dy ox f n i j k).mono (by linarith only [(disp_pos _ _).trans dx,ox.pos])
    have v := (direct dx dy ox f (-n) (i+n) j (k-n*j)).symm.right (x^(-n).val)⁻¹
    rw [add_neg_cancel_right,neg_mul,sub_neg_eq_add,sub_add_cancel,mul_inv_cancel_right,disp_inv] at v
    have neg : (-n).val = 19-n.val := by
      rw [ZMod.neg_val,if_neg (by intro z;subst n;norm_num at hn)]
    rw [arc,min_eq_right (by omega),←neg]
    exact (((complement ox n).left _).trans v).mono
      (by linarith only [disp_digit dx (-n),(disp_pos _ _).trans dx,ox.pos])
  · have a := (oy.add_exponents j n).left (x^i.val)
    rw [←mul_assoc] at a
    apply ((((drop f i j k).right _).trans a).trans (drop f i (j+n) k).symm).mono
    linarith only [disp_digit dy n,(disp_pos _ _).trans dx,ox.pos]

theorem flatBounds (n i j k : F) :
    WeightedNear D (flatStep e μ j*arc n+flatBase e μ o) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (flatBase e μ o) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (flatStep e μ j*arc n+flatBase e μ o) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (flatBase e μ o) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have u := flatForward dx dy ox oy f n i j k
  have a := (flatForward dx dy ox oy f n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (flatForward dx dy ox oy f n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  unfold flatBase
  exact ⟨u.1.mono (by linarith only [(disp_pos _ _).trans dx]),u.2.mono (by linarith only [(disp_pos _ _).trans dx]),
    a.mono (by linarith only [(disp_pos _ _).trans dx,disp_digit dx n]),
    b.mono (by linarith only [(disp_pos _ _).trans dx,disp_digit dy n])⟩

#print axioms flatBounds
end
end MIPStar.Connes.Phase3Obstruction.Atlas
