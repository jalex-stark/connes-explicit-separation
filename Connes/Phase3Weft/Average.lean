import Connes.Phase3Weft.Row

/-! Realize the symmetric order mixture as one POVM on the original
Alice space, retaining Bob's measurement and the normalized state. -/
namespace MIPStar.Connes.Phase3Weft
open Square Matrix AltPort Finset Weft
open scoped ComplexOrder Kronecker
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 1300000

def average (A B : POVM I (Fin d)) : POVM I (Fin d) where
  E a := (1/2:ℝ) • (A.E a + B.E a)
  posSemidef a := ((A.posSemidef a).add (B.posSemidef a)).smul (by norm_num)
  sum_eq_one := by
    rw [← Finset.smul_sum,sum_add_distrib,A.sum_eq_one,B.sum_eq_one,
      ← two_smul ℝ,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]

def flipped (s : Layout n l t) (P : Fin l → Obs d) : Fin l ⊕ Fin t → I → M d :=
  Sum.elim (fun x => (P x).P)
    (fun i a => readBit P (s.moved i).first a * readBit P (s.moved i).last a)

theorem flipped_sum (g : s.Valid c) (P : Fin l → Obs d) (x : Fin l ⊕ Fin t) :
    ∑ a, (flipped s P x a)ᴴ * flipped s P x a = 1 := by
  cases x with
  | inl x => exact operator_sum g P (.inl x)
  | inr i => exact sequential _ _ (g.rows i).2.1.symm

def balanced (g : s.Valid c) (u : Weft.Trial (s.board c) T ε) (ht : size T = 1) :
    QStrategy (Fin n) (Fin m) I I (Fin d) (Fin k) where
  ψ := Trit.vec T
  norm_ψ := Trit.normalized ht
  alice x := average (measurement _ (operator_sum g u.P (s.restore x)))
    (measurement _ (flipped_sum g u.P (s.restore x)))
  bob y := measurement _ (transpose_sum (u.Q (Fin.castAdd t y)))

theorem half_probability (A B : M d) (V : M k) (T : Rect d k) :
    (star (Trit.vec T) ⬝ᵥ
      ((((1/2:ℝ) • (Aᴴ*A + Bᴴ*B)) ⊗ₖ (Vᵀᴴ*Vᵀ)) *ᵥ Trit.vec T)).re =
      (size (A*T*V)^2 + size (B*T*V)^2)/2 := by
  have q (X : M d) := Dilate.rect_probability X Vᵀ (Trit.vec T)
  simp only [transpose_transpose,show Dilate.rect (Trit.vec T) = T from rfl] at q
  rw [Matrix.smul_kronecker,Matrix.add_kronecker,Matrix.smul_mulVec,
    Matrix.add_mulVec,dotProduct_smul,dotProduct_add,Complex.smul_re,Complex.add_re,
    smul_eq_mul,← q,← q]
  unfold size
  ring

def entry (s : Layout n l t) (P : Fin l → Obs d) (x : Fin l ⊕ Fin t) (a : I)
    (T : Rect d k) (V : M k) :=
  (size (operator s P x a*T*V)^2 + size (flipped s P x a*T*V)^2)/2

theorem balanced_corr (g : s.Valid c) (u : Weft.Trial (s.board c) T ε)
    (ht : size T = 1) (x : Fin n) (y : Fin m) (a b : I) :
    (balanced g u ht).corr x y a b =
      entry s u.P (s.restore x) a T ((u.Q (Fin.castAdd t y)).P b) :=
  half_probability _ _ _ _

#print axioms half_probability
#print axioms balanced_corr
end
end MIPStar.Connes.Phase3Weft
