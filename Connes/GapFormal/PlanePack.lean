import Connes.GapFormal.PlaneZeros

/-! costlines.tex. Rectangular coefficient arrays for finite counting. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


section
variable {R : Type} [CommRing R]

/-- Form a univariate polynomial from a bounded coefficient vector (sec:planes). -/
def pack (v : Fin n → R) := ∑ i, C (v i)*X^i.val

/-- Read back any packed coefficient (sec:planes). -/
lemma pack_coeff (v : Fin n → R) (i : Fin n) :
    (pack v).coeff i.val = v i := by
  simp only [pack,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
  simp

/-- Packing a coefficient vector is injective (sec:planes). -/
lemma pack_inj : Function.Injective (@pack n R _) := by
  intro v w e
  exact funext fun i => (pack_coeff v i).symm.trans ((congrArg
    (fun p : R[X] => p.coeff i.val) e).trans (pack_coeff w i))

/-- Bound the degree by the length of the coefficient vector (sec:planes). -/
lemma pack_degree (v : Fin n → R) (h : 0 < n) : (pack v).natDegree < n := by
  refine Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=n-1) ?_) (by omega)
  intro i _
  exact natDegree_C_mul_X_pow_le _ _ |>.trans (by omega)

end

/-- Rectangular table of coefficients over the field (sec:planes). -/
abbrev Table (F : Type) (n m : ℕ) := Fin m → Fin n → F

/-- Pack the table into a bivariate polynomial (sec:planes). -/
def block (v : Table F n m) : F[X][Y] := pack (fun i => pack (v i))

/-- Bivariate coefficient packing is injective (sec:planes). -/
lemma block_inj : Function.Injective (block (F:=F) (n:=n) (m:=m)) := by
  intro v w h
  have i : (fun j => pack (v j)) = fun j => pack (w j) := pack_inj h
  exact funext fun j => pack_inj (congrFun i j)

/-- The row count bounds the second degree (sec:planes). -/
lemma block_y (v : Table F n m) (h : 0 < m) : dy (block v) < m :=
  pack_degree _ h

/-- The column count bounds the first degree (sec:planes). -/
lemma block_x (v : Table F n m) (h : 0 < n) : dx (block v) < n := by
  rw [dx,block,pack,map_sum]
  refine Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=n-1) ?_) (by omega)
  intro i _
  rw [map_mul,map_pow,swap_C,swap_Y]
  refine natDegree_mul_le.trans ?_
  rw [← C_pow,natDegree_C,add_zero]
  exact natDegree_map_le.trans (Nat.le_sub_one_of_lt (pack_degree (v i) h))

#print axioms block_inj
#print axioms block_x
end MIPStar.GapFormal.ScalePrice.Plane
