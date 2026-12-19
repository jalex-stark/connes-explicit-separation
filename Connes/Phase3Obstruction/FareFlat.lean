import Connes.Phase3Obstruction.FareShear

/-! As in Flat, discard the two central digits before commuting the
remaining powers. In the first coordinate use the shorter signed
arc, and in the second no commute is required. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open AltPort Crown Crown.Grid Weighted FiveSharp ConnesSeven Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 820000
set_option maxRecDepth 16000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {e θ : ℝ}

section
variable (p : Section D θ x y) (h : WeightedNear D (340*θ) (ck x y) 1)
include p h

theorem commuteFlat (n j : F) :
    WeightedNear D (6890*(n.val:ℝ)*θ) (y^j.val*x^n.val) (x^n.val*y^j.val) := by
  have v : WeightedNear D (368*θ) (y*x) (x*y) :=
    h.ck_one.symm.mono (by linarith only [disp_mul y x D,p.dx,p.dy])
  have l : WeightedNear D (6876*θ) (y^j.val*x) (x*y^j.val) := by
    apply (commuteDigit v j.val).mono
    linarith only [mul_le_mul_of_nonneg_left p.dy (Nat.cast_nonneg (α:=ℝ) j.val),
      mul_le_mul_of_nonneg_right (Residue.val_bound j) p.pos]
  apply (commuteDigit l.symm n.val).symm.mono
  linarith only [mul_le_mul_of_nonneg_left p.dx (Nat.cast_nonneg (α:=ℝ) n.val)]

theorem direct (n i j k : F) :
    WeightedNear D ((6890*(n.val:ℝ)+13100)*θ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) := by
  have d := dropFlat p h i j k
  have a := (commuteFlat p h n j).left (x^i.val)
  rw [← mul_assoc,← mul_assoc] at a
  have b := (p.ox.add_exponents i n).right (y^j.val)
  apply ((((d.right _).trans a).trans b).trans (dropFlat p h (i+n) j (k-n*j)).symm).mono
  linarith only [disp_digit p.dx n,disp_digit p.dy j,p.pos]

theorem flatForward (n i j k : F) :
    WeightedNear D ((6890*arc n+13700)*θ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (13700*θ) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  constructor
  · by_cases hn : n.val ≤ 9
    · rw [arc,min_eq_left (by omega)]
      exact (direct p h n i j k).mono (by linarith only [p.pos])
    have v := (direct p h (-n) (i+n) j (k-n*j)).symm.right (x^(-n).val)⁻¹
    rw [add_neg_cancel_right,neg_mul,sub_neg_eq_add,sub_add_cancel,mul_inv_cancel_right,disp_inv] at v
    have neg : (-n).val = 19-n.val := by
      rw [ZMod.neg_val,if_neg (by intro z;subst n;norm_num at hn)]
    rw [arc,min_eq_right (by omega),←neg]
    exact (((Carry.complement p.ox n).left _).trans v).mono
      (by linarith only [disp_digit p.dx (-n),p.pos])
  · have a := (p.oy.add_exponents j n).left (x^i.val)
    rw [←mul_assoc] at a
    apply ((((dropFlat p h i j k).right _).trans a).trans (dropFlat p h i (j+n) k).symm).mono
    linarith only [disp_digit p.dy n,p.pos]

def feeX (n : F) := 6890*arc n+14000

theorem flatBounds (n i j k : F) :
    WeightedNear D (feeX n*θ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (14000*θ) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (feeX n*θ) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (14000*θ) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have u := flatForward p h n i j k
  have a := (flatForward p h n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (flatForward p h n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  unfold feeX
  exact ⟨u.1.mono (by linarith only [p.pos]),u.2.mono (by linarith only [p.pos]),
    a.mono (by linarith only [p.pos,disp_digit p.dx n]),
    b.mono (by linarith only [p.pos,disp_digit p.dy n])⟩

end
variable {B : Base d} {X : CMatrix d} {ε L : ℝ}

theorem flatPanel (u : Raw B D ε) (r : Rate D X L) (a b : Fin 5)
    (c : WeightedNear D (340*ε) (ck (B.H a) (B.H b)) 1) :
    panel B a b X ≤ 4*ε^2*2750000000 + 32*L := by
  rw [eval_panel]
  apply avg_le
  intro i
  apply avg_le
  intro j
  apply avg_le
  intro k
  have m (n : F) : lane B a b i j k n X ≤ (4*ε^2)*(feeX n^2+14000^2)+32*L := by
    obtain ⟨p,q,s,t⟩ := flatBounds (u.section_data a b) c n i j k
    have v : lane B a b i j k n X ≤ 2*(feeX n*ε)^2+8*L +
        (2*(14000*ε)^2+8*L + (2*(feeX n*ε)^2+8*L + (2*(14000*ε)^2+8*L))) := by
      rw [lane,LinearMap.sum_apply]
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
      exact add_le_add (r p) (add_le_add (r q) (add_le_add (r s) (r t)))
    exact v.trans_eq (by ring)
  apply (avg_mono m).trans
  rw [avg_add,avg_mul,avg_add,avg_const,avg_const]
  unfold feeX
  rw [Oriented.arcSq]
  linarith only [sq_nonneg ε]

#print axioms flatPanel
end
end MIPStar.Connes.Phase3Obstruction.Fare
