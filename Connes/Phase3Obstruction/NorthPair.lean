import Connes.Phase3Obstruction.NorthCopy

/-! Compare with the conjugated representative using its section
at first coordinate zero. The two central digits remain explicit. -/
namespace MIPStar.Connes.Phase3Obstruction.North
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
open Atlas (Section Replica)
open Model (conjugateMul)
open Compass (roll axis)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {a b v h o μ δ : ℝ}

def fee (μ δ : ℝ) : ℝ := 2*δ+22*μ

theorem left (p : Replica D x y a b v h o μ δ) (dx : disp x D ≤ μ) (dy : disp y D ≤ μ)
    (ox : WeightedNear D o (x^19) 1) (n i j k : F) :
    WeightedNear D (roll a b v h o j*arc n + (6*o+36*v+18*δ+150*μ) +
      Compass.delta b v h o n j k+a*Compass.advance n j k + k.val * fee μ δ+(k-n*j).val * fee μ δ)
      (section19 x y i j k*x^n.val) (section19 x y (i+n) j (k-n*j)) := by
  obtain ⟨r,l,m,f,g,t,w⟩ := p
  have o' := ad_move f.ox r
  rw [ad_pow] at o'
  have z := signed t dx ox (o'.mono (by linarith only [g])) n
  have a₀ := ((digit t dx dy k).left (y^j.val)).mul z
  have a₁ := (((z.symm.left (x^i.val)).trans (ox.add_exponents i n)).right (y^j.val)).right
    (ck x y ^ (k-n*j).val)
  have a₂ := (digit t dx dy (k-n*j)).left (x^i.val * ad r l^n.val * y^j.val)
  have u := turnNear (Compass.forward f n 0 j k).1 r
  simp only [section19,ZMod.val_zero,pow_zero,one_mul,zero_add,
    conjugateMul,ad_pow,ad_ck,←w] at u
  have c := ((a₀.trans u).left (x^i.val))
  simp only [←mul_assoc] at c a₁ a₂
  apply (c.trans (a₂.symm.trans a₁)).mono
  have u' : disp (ck x y) D ≤ 4*μ := (disp_ck _ _ _).trans (by linarith only [dx,dy])
  have m := (disp_pow (ck x y) (k-n*j).val D).trans
    (mul_le_mul_of_nonneg_left u' (by positivity))
  unfold fee
  linarith only [g,disp_digit dy j,disp_digit dx n,m,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.val) ((disp_pos _ _).trans dx)]

theorem right (p : Replica D x y a b v h o μ δ) (dx : disp x D ≤ μ) (dy : disp y D ≤ μ)
    (n i j k : F) :
    WeightedNear D ((axis b v h o + b*Compass.center k)*arc n + (6*o+36*v+18*δ+150*μ) +
      k.val * fee μ δ+k.val * fee μ δ)
      (section19 x y i j k*y^n.val) (section19 x y i (j+n) k) := by
  obtain ⟨r,l,m,f,g,t,w⟩ := p
  have a₀ := ((digit t dx dy k).left (y^j.val)).right (y^n.val)
  have a₁ := (digit t dx dy k).left (y^(j+n).val)
  have u := turnNear (Compass.forward f n 0 j k).2 r
  simp only [section19,ZMod.val_zero,pow_zero,one_mul,
    conjugateMul,ad_pow,ad_ck,←w] at u
  have c := ((a₀.trans u).trans a₁.symm).left (x^i.val)
  simp only [←mul_assoc] at c
  apply c.mono
  unfold fee
  have m := (disp_pos _ _).trans dy
  linarith only [g,disp_digit dy n,t.pos,m,f.ox.pos,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.val) m]

#print axioms left
#print axioms right
end
end MIPStar.Connes.Phase3Obstruction.North
