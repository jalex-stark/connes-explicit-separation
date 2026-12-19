import Connes.Phase3Small.BirchLoss
import Connes.Weft.Derive

/-! Dilation of the repaired measurements, preserving each joint
amplitude before applying the stronger board reader. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Weft Matrix Finset AltPort
open Braid.Frame (table)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}

theorem layer (A : Fin 51 → I → M d) (Q : Fin 31 → Obs k)
    (h : ∀ x, ∑ a, (A x a)ᴴ * A x a = 1) (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k') (P' : Fin 51 → Obs d') (Q' : Fin 31 → Obs k'),
      size Y = 1 ∧ ∀ x y a b, size ((P' x).P a*Y*(Q' y).P b) = size (A x a*T*(Q y).P b) := by
  let g : QStrategy (Fin 51) (Fin 31) I I (Fin d) (Fin k) :=
    { ψ := Trit.vec T
      norm_ψ := Trit.normalized ht
      alice x := measurement _ (h x)
      bob y := measurement _ (transpose_sum (Q y)) }
  obtain ⟨d',k',_,_,Y,P,R,e,hp,hq,hr⟩ := Dilate.rectangular g
  refine ⟨_,_,Y,fun x => ⟨P x,hp x⟩,fun y => ⟨R y,hq y⟩,e,?_⟩
  intro x y a b
  have f := Dilate.rect_probability (A x a) ((Q y).P b)ᵀ (Trit.vec T)
  rw [transpose_transpose, show Dilate.rect (Trit.vec T) = T from rfl] at f
  exact (sq_eq_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
    ((hr x y a b).trans f.symm)

def certify (c : Board 51 31) (P : Fin 51 → Obs d) (Q : Fin 31 → Obs k)
    (e : 0 ≤ ε) (p : ∀ x y, y ∈ c.choices x → ∀ a b, c.check x y a b = false →
      size ((P x).P a*T*(Q y).P b) ≤ ε) :
    Attempt c T (8*ε) where
  P := P
  Q := Q
  pos := by positivity
  test x y w a b mask _ ok := by
    apply Square.restricted _ (by positivity) a b mask ok
    have h : 0 ≤ ε^2 := sq_nonneg _
    refine le_trans (sum_le_sum (g:=fun _ => ∑ _ : I, ε^2) fun i _ =>
      sum_le_sum fun j _ => ?_) ?_
    · cases z : c.check x y i j
      · exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (p x y w i j z) 2
      · exact h
    · rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
      exact le_of_eq (by push_cast; ring)

theorem rebuild (s : Attempt page T ε) (p : Safe s) (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧ Nonempty (Attempt table Y (43288*ε)) := by
  obtain ⟨d',k',Y,P,Q,e,h⟩ := layer (answer s) s.Q (complete s) ht
  rw [show 43288*ε = 8*(5411*ε) by ring]
  refine ⟨_,_,Y,e,⟨certify table P Q (by linarith only [s.pos]) ?_⟩⟩
  intro x y w a b z
  rw [h]
  exact cost s x y a b p w z

#print axioms layer
#print axioms certify
#print axioms rebuild
end
end MIPStar.Connes.Phase3Small.Birch
