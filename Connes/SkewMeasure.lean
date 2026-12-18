module

public import Connes.SkewChart

@[expose] public section
/-! SKEW §4. Translate in the chart before paying for generator
replacement. Only one power of the replaced generator is charged. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ConnesSeven ThomGame.Analysis Residue
variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}
  (p : Clean δ a b) (u : Near (2*δ) x a) (v : Near (2*δ) y b)
include p u v

theorem translated (n i j k : F) :
    Near (1126*δ) (section19 a b i j k*x^n.val)
        (section19 a b (i+n) j (k-n*j)) ∧
      Near (370*δ) (section19 a b i j k*y^n.val)
        (section19 a b i (j+n) k) := by
  have h := powers p n i j k
  have w := mul_le_mul_of_nonneg_right (val_bound n) p.ox.pos
  exact ⟨(((u.pow n.val).left _).trans h.1).mono (by linarith only [w]),
    (((v.pow n.val).left _).trans h.2).mono (by linarith only [w])⟩

theorem chart (hx : matrixOpNorm X ≤ 1) :
    Chart (2252*δ) (740*δ) a b x y X where
  powers n i j k :=
    ⟨((translated p u v n i j k).1.action hx).trans_eq (by ring),
      ((translated p u v n i j k).2.action hx).trans_eq (by ring)⟩
  inverse_powers n i j k := by
    have l := (translated p u v n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
    have r := (translated p u v n i (j-n) k).2.symm.right (y^n.val)⁻¹
    rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right] at l
    rw [sub_add_cancel, mul_inv_cancel_right] at r
    exact ⟨(l.action hx).trans_eq (by ring),(r.action hx).trans_eq (by ring)⟩

#print axioms chart
end MIPStar.Connes.Skew
