module

public import Connes.GyzInterface
public import Connes.Dilate.Statement
public import Connes.Win.Statement

@[expose] public section
/-! SQUARES §3. Use rectangular state matrices throughout. Left actions
and (already transposed) right actions commute by associativity. -/
namespace MIPStar.Connes.Square

open ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

abbrev U (n : ℕ) := UnitaryMatrix n
abbrev M (n : ℕ) := CMatrix n
abbrev Rect (d k : ℕ) := Matrix (Fin d) (Fin k) ℂ

variable {d k : ℕ} {a b : ℝ} {X Y Z W : Rect d k}

abbrev size (X : Rect d k) := rectHSNorm 1 X

/-- Distance measured in the ordinary Frobenius norm. -/
def Close (a : ℝ) (X Y : Rect d k) := size (X-Y) ≤ a

theorem size_neg (X : Rect d k) : size (-X) = size X := by
  rw [← neg_one_smul ℂ X, size, size, rectHSNorm_smul, norm_neg, norm_one, one_mul]

theorem size_sub_le (X Y : Rect d k) : size (X-Y) ≤ size X + size Y := by
  rw [sub_eq_add_neg]
  exact (rectHSNorm_add_le _ _ _).trans_eq (congrArg (size X + ·) (size_neg Y))

theorem size_sum {ι : Type*} (s : Finset ι) (f : ι → Rect d k) :
    size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size]
  | @insert i s ei ih =>
    rw [Finset.sum_insert ei, Finset.sum_insert ei]
    exact (rectHSNorm_add_le _ _ _).trans (add_le_add le_rfl ih)

theorem proj_le {p : M d} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  letI : CStarAlgebra (M d) := {}
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp.nonneg).mpr hp.le_one

namespace Close

theorem refl (X : Rect d k) : Close 0 X X := by simp [Close, size]

theorem mono (h : Close a X Y) (p : a ≤ b) : Close b X Y := le_trans h p

theorem symm (h : Close a X Y) : Close a Y X := by
  rw [Close, size, rectHSNorm_sub_comm]; exact h

theorem trans (h : Close a X Y) (t : Close b Y Z) : Close (a+b) X Z := by
  rw [Close, ← sub_add_sub_cancel X Y Z]
  exact (rectHSNorm_add_le _ _ _).trans (add_le_add h t)

theorem add (h : Close a X Y) (t : Close b Z W) : Close (a+b) (X+Z) (Y+W) := by
  rw [Close, show X + Z - (Y + W) = X - Y + (Z-W) by abel]
  exact (rectHSNorm_add_le _ _ _).trans (add_le_add h t)

theorem neg (h : Close a X Y) : Close a (-X) (-Y) := by
  rw [Close, neg_sub_neg, size, rectHSNorm_sub_comm]; exact h

theorem bound (h : Close a X Y) : size X ≤ size Y + a := by
  have t := rectHSNorm_add_le 1 Y (X-Y)
  rw [add_sub_cancel] at t
  exact t.trans (add_le_add le_rfl h)

theorem left (h : Close a X Y) (u : U d) : Close a (u.val*X) (u.val*Y) := by
  rw [Close, ← Matrix.mul_sub, size, rectHSNorm_unitary_mul]; exact h

theorem right (h : Close a X Y) (v : U k) : Close a (X*v.val) (Y*v.val) := by
  rw [Close, ← Matrix.sub_mul, size, rectHSNorm_mul_unitary]; exact h

theorem lproj (h : Close a X Y) {P : M d} (hp : IsStarProjection P) :
    Close a (P*X) (P*Y) := by
  rw [Close, ← Matrix.mul_sub]
  exact (rectHSNorm_mul_le_left _ _ _).trans
    (by simpa only [one_mul] using
      mul_le_mul (proj_le hp) h (rectHSNorm_nonneg _ _) zero_le_one)

theorem rproj (h : Close a X Y) {P : M k} (hp : IsStarProjection P) :
    Close a (X*P) (Y*P) := by
  rw [Close, ← Matrix.sub_mul]
  exact (rectHSNorm_mul_le_right _ _ _).trans
    (by simpa only [mul_one] using
      mul_le_mul h (proj_le hp) (norm_nonneg _) ((rectHSNorm_nonneg _ _).trans h))

theorem sum {ι : Type*} [Fintype ι] {f g : ι → Rect d k}
    (h : ∀ i, Close a (f i) (g i)) :
    Close (Fintype.card ι * a) (∑ i, f i) (∑ i, g i) := by
  rw [Close, ← Finset.sum_sub_distrib]
  apply (size_sum _ _).trans
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => show size (f i-g i) ≤ a from h i)

end Close

/-- Left and right actions of genuine unitary matrices. -/
abbrev L (u : U d) (X : Rect d k) := u.val * X
abbrev R (v : U k) (X : Rect d k) := X * v.val

theorem L_one (X : Rect d k) : L 1 X = X := Matrix.one_mul _
theorem R_one (X : Rect d k) : R 1 X = X := Matrix.mul_one _

theorem L_mul (u v : U d) (X : Rect d k) : L (u*v) X = L u (L v X) :=
  Matrix.mul_assoc _ _ _

theorem R_mul (u v : U k) (X : Rect d k) : R (u*v) X = R v (R u X) :=
  (Matrix.mul_assoc _ _ _).symm

theorem LR (u : U d) (v : U k) (X : Rect d k) : L u (R v X) = R v (L u X) :=
  (Matrix.mul_assoc _ _ _).symm

theorem L_neg (u : U d) (X : Rect d k) : L (-u) X = -(L u X) := Matrix.neg_mul _ _
theorem R_neg (u : U k) (X : Rect d k) : R (-u) X = -(R u X) := Matrix.mul_neg _ _

#print axioms Close.lproj
#print axioms Close.rproj

end
end MIPStar.Connes.Square
