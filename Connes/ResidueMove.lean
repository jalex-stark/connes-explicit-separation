module

public import Connes.ResidueWalk
public import Connes.FiveSharp.Shift

@[expose] public section
/-! RESIDUE §2. Move both ends of a section comparison from clean
representatives. The discrepancy is paid once per word. -/
namespace MIPStar.Connes.Residue
open Crown Crown.Grid ConnesSeven ThomGame.Analysis

variable {d : ℕ} {x y a b : UnitaryMatrix d} {δ α β : ℝ}

def Close (δ α : ℝ) (x y : UnitaryMatrix d) : Prop :=
  ∃ a b, Clean δ a b ∧ Near α x a ∧ Near α y b

theorem Clean.close (p : Clean δ x y) (h : 0 ≤ α) : Close δ α x y :=
  ⟨x,y,p,(Near.refl _).mono h,(Near.refl _).mono h⟩

theorem Close.symm (p : Close δ α x y) : Close δ α y x := by
  obtain ⟨u,v,g,h,k⟩ := p
  exact ⟨v,u,g.symm,k,h⟩

theorem Close.rotate (p : Close δ α x y) (r : UnitaryMatrix d)
    (u : Near β (ad r x) a) (v : Near β (ad r y) b) : Close δ (β+α) a b := by
  obtain ⟨s,t,g,h,k⟩ := p
  exact ⟨_,_,g.conj r,u.symm.trans (h.conj r),v.symm.trans (k.conj r)⟩

theorem Close.mono (p : Close δ α x y) (m : α ≤ β) : Close δ β x y := by
  obtain ⟨u,v,g,h,k⟩ := p
  exact ⟨u,v,g,h.mono m,k.mono m⟩

private theorem moved (u : Near (2*δ) x a) (v : Near (2*δ) y b)
    (i j k : F) : Near (216*δ) (section19 x y i j k) (section19 a b i j k) := by
  apply (((u.pow i.val).mul (v.pow j.val)).mul ((u.comm v).pow k.val)).mono
  have t : 0 ≤ δ := by linarith only [u.pos]
  have h (n : F) := mul_le_mul_of_nonneg_right (val_bound n) t
  linarith only [h i,h j,h k]

theorem Close.powers (p : Close δ (2*δ) x y) (n i j k : F) :
    Near (2521*δ) (section19 x y i j k * x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
      Near (2521*δ) (section19 x y i j k * y^n.val)
        (section19 x y i (j+n) k) := by
  obtain ⟨u,v,g,h,f⟩ := p
  have m := moved h f
  have l : 216*δ + n.val*(2*δ) + 2053*δ + 216*δ ≤ 2521*δ := by
    linarith only [mul_le_mul_of_nonneg_right (val_bound n) g.ox.pos]
  have a := g.powers n i j k
  exact ⟨((((m i j k).mul (h.pow n.val)).trans a.1).trans (m _ _ _).symm).mono l,
    ((((m i j k).mul (f.pow n.val)).trans a.2).trans (m _ _ _).symm).mono l⟩

theorem Close.inverse_powers (p : Close δ (2*δ) x y) (n i j k : F) :
    Near (2521*δ) (section19 x y i j k * (x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
      Near (2521*δ) (section19 x y i j k * (y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have a := (p.powers n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (p.powers n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right] at a
  rw [sub_add_cancel, mul_inv_cancel_right] at b
  exact ⟨a,b⟩

theorem Close.shift (p : Close δ (2*δ) x y) {X : CMatrix d} (h : matrixOpNorm X ≤ 1) :
    FiveSharp.Shift (5042*δ) x y X where
  powers n i j k :=
    ⟨((p.powers n i j k).1.action h).trans_eq (by ring),
      ((p.powers n i j k).2.action h).trans_eq (by ring)⟩
  inverse_powers n i j k :=
    ⟨((p.inverse_powers n i j k).1.action h).trans_eq (by ring),
      ((p.inverse_powers n i j k).2.action h).trans_eq (by ring)⟩

#print axioms Close.shift
end MIPStar.Connes.Residue
