import Connes.MatrixSupport.Trace
import Connes.BlockBias.Read
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Tensor two copies of a rectangular state and reindex their coordinates. -/
namespace MIPStar.Connes.BlockBias
open MIPStar.Connes.MatrixSupport

open Square AltPort Matrix
open scoped Kronecker
noncomputable section

variable {d k m : ℕ} {a b : ℝ} {X Y T S : Rect d k}

def flatten (d : ℕ) : Fin (d*d) ≃ Fin d × Fin d := finProdFinEquiv.symm

def box (X Y : Rect d k) : Rect (d*d) (k*k) :=
  (X ⊗ₖ Y).submatrix (flatten d) (flatten k)

theorem box_mul (X Y : Rect d k) (T S : Rect k m) :
    box X Y * box T S = box (X*T) (Y*S) := by
  rw [box,box,box,submatrix_mul_equiv,← mul_kronecker_mul]

theorem box_one : box (1 : M d) 1 = 1 := by
  rw [box,one_kronecker_one,submatrix_one_equiv]

theorem box_star (X Y : Rect d k) : (box X Y)ᴴ = box Xᴴ Yᴴ := by
  rw [box,box,conjTranspose_submatrix,conjTranspose_kronecker]

theorem box_trace (X Y : M d) : trace (box X Y) = trace X * trace Y := by
  rw [← trace_kronecker]
  exact (flatten d).sum_comp fun i => (X ⊗ₖ Y) i i

theorem box_size (X Y : Rect d k) : size (box X Y) = size X * size Y := by
  simp only [size,rectHSNorm_eq_sqrt_gram,box_star,box_mul,box_trace,
    Nat.cast_one,div_one]
  rw [rectangular_trace_gram,rectangular_trace_gram,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re,Real.sqrt_mul (by positivity)]

theorem box_sub_left (X Y T : Rect d k) : box X T - box Y T = box (X-Y) T := by
  ext i j
  exact (sub_mul _ _ _).symm

theorem box_sub_right (X Y T : Rect d k) : box T X - box T Y = box T (X-Y) := by
  ext i j
  exact (mul_sub _ _ _).symm

theorem box_neg (X Y : Rect d k) : box (-X) (-Y) = box X Y := by
  ext i j
  exact neg_mul_neg _ _

theorem box_close (p : Square.Close a X Y) (q : Square.Close b T S) (y : size Y = 1) (t : size T = 1) :
    Square.Close (a+b) (box X T) (box Y S) := by
  refine Square.Close.trans (Y := box Y T) ?_ ?_
  · rw [Square.Close,box_sub_left,box_size,t,mul_one]
    exact p
  · rw [Square.Close,box_sub_right,box_size,y,one_mul]
    exact q

def both : U d × U d →* U (d*d) where
  toFun x := ⟨box x.1.val x.2.val,by
    constructor
    · change (box _ _)ᴴ * box _ _ = 1
      rw [box_star,box_mul,show x.1.valᴴ*x.1.val = 1 from x.1.prop.1,
        show x.2.valᴴ*x.2.val = 1 from x.2.prop.1,box_one]
    · change box _ _ * (box _ _)ᴴ = 1
      rw [box_star,box_mul,show x.1.val*x.1.valᴴ = 1 from x.1.prop.2,
        show x.2.val*x.2.valᴴ = 1 from x.2.prop.2,box_one]⟩
  map_one' := Subtype.ext box_one
  map_mul' x y := Subtype.ext (box_mul _ _ _ _).symm

theorem both_L (p q : U d) (T S : Rect d k) :
    L (both (p,q)) (box T S) = box (L p T) (L q S) := box_mul _ _ _ _

theorem both_R (p q : U k) (T S : Rect d k) :
    R (both (p,q)) (box T S) = box (R p T) (R q S) := box_mul _ _ _ _

theorem both_sign : both ((-1 : U d),1) = -1 := by
  apply Subtype.ext
  change box (-1 : M d) 1 = -1
  rw [← box_one]
  ext i j
  exact neg_mul _ _

theorem both_step {p q : U d} {r s : U k} (h : size T = 1)
    (x : Step a T T p r) (y : Step b T T q s) :
    Step (a+b) (box T T) (box T T) (both (p,q)) (both (r,s)) := by
  rw [Step,both_L,both_R]
  apply box_close x y
  · exact (rectHSNorm_mul_unitary 1 T r).trans h
  · exact (rectHSNorm_unitary_mul 1 q T).trans h

theorem both_vec {p q r s : U d} (h : size T = 1)
    (x : AtVec T a p r) (y : AtVec T b q s) :
    AtVec (box T T) (a+b) (both (p,q)) (both (r,s)) := by
  rw [AtVec,both_L,both_L]
  exact box_close x y ((rectHSNorm_unitary_mul 1 r T).trans h)
    ((rectHSNorm_unitary_mul 1 q T).trans h)

#print axioms both_step
#print axioms both_vec

end
end MIPStar.Connes.BlockBias
