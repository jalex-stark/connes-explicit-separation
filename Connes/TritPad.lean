module

public import Connes.TritAnswer
public import Connes.Dilate.Main

@[expose] public section
/-! TRIT §2. Extend by zero effects, dilate, then merge. The spurious
projections annihilate the state, even though they can be nonzero. -/
namespace MIPStar.Connes.Trit

open Matrix Square ThomGame.Analysis
open scoped Kronecker ComplexOrder
noncomputable section

variable {X Y ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ternary (P : POVM J ι) : POVM I ι where
  E := ![P.E 0,P.E 1,P.E 2,0]
  posSemidef := by
    intro a
    fin_cases a
    · exact P.posSemidef 0
    · exact P.posSemidef 1
    · exact P.posSemidef 2
    · exact PosSemidef.zero
  sum_eq_one := by
    rw [Fin.sum_univ_four]
    change P.E 0 + P.E 1 + P.E 2 + 0 = 1
    rw [add_zero,← Fin.sum_univ_three,P.sum_eq_one]

def binary (Q : POVM K κ) : POVM I κ where
  E := ![Q.E 0,Q.E 1,0,0]
  posSemidef := by
    intro b
    fin_cases b
    · exact Q.posSemidef 0
    · exact Q.posSemidef 1
    · exact PosSemidef.zero
    · exact PosSemidef.zero
  sum_eq_one := by
    rw [Fin.sum_univ_four]
    change Q.E 0 + Q.E 1 + 0 + 0 = 1
    rw [add_zero,add_zero,← Fin.sum_univ_two,Q.sum_eq_one]

variable (S : QStrategy X Y J K ι κ)

def pad : QStrategy X Y I I ι κ :=
  ⟨S.ψ,S.norm_ψ,fun x => ternary (S.alice x),fun y => binary (S.bob y)⟩

theorem pad_zero {d k : ℕ} (Z : Rect d k) (h : size Z ^ 2 = 0) : Z = 0 :=
  (rectHSNorm_eq_zero_iff (by decide : 0 < 1) Z).mp (sq_eq_zero_iff.mp h)

theorem rectangle :
    ∃ (d k : ℕ) (T : Rect d k) (P : X → Obs d) (Q : Y → Obs k), size T = 1 ∧
      ∀ x y a b, size (face (P x) a*T*reply (Q y) b)^2 = S.corr x y a b := by
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,r⟩ := Dilate.rectangular (pad S)
  refine ⟨d,k,T,fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,ht,?_⟩
  intro x y a b
  have ex (j : I) : P x 3*T*Q y j = 0 := by
    apply pad_zero
    rw [r]
    change (star S.ψ ⬝ᵥ (((0 : Matrix ι ι ℂ) ⊗ₖ _) *ᵥ S.ψ)).re = 0
    simp
  have ey (i : I) (j : I) (e : j = 2 ∨ j = 3) : P x i*T*Q y j = 0 := by
    apply pad_zero
    rw [r]
    rcases e with rfl | rfl <;>
      change (star S.ψ ⬝ᵥ ((_ ⊗ₖ (0 : Matrix κ κ ℂ)) *ᵥ S.ψ)).re = 0 <;> simp
  have l (j : I) : face ⟨P x,hp x⟩ a*T*Q y j = P x a.castSucc*T*Q y j := by
    fin_cases a
    · rfl
    · rfl
    · rw [show (⟨2,by decide⟩ : J) = 2 by rfl,face_last,Matrix.add_mul,Matrix.add_mul]
      change P x 2*T*Q y j + P x 3*T*Q y j = P x 2*T*Q y j
      rw [ex,add_zero]
  have g : face ⟨P x,hp x⟩ a*T*reply ⟨Q y,hq y⟩ b =
      P x a.castSucc*T*Q y b.castSucc.castSucc := by
    fin_cases b
    · exact l 0
    · change face ⟨P x,hp x⟩ a*T*reply ⟨Q y,hq y⟩ 1 = P x a.castSucc*T*Q y 1
      rw [reply_last,Matrix.mul_add,Matrix.mul_add,l,l,l,
        ey _ 2 (.inl rfl),ey _ 3 (.inr rfl),add_zero,add_zero]
  rw [g,r]
  fin_cases a <;> fin_cases b <;> rfl

#print axioms rectangle

end
end MIPStar.Connes.Trit
