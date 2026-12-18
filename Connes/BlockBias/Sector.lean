module

public import Connes.BlockBias.Tensor

@[expose] public section
/-! Select a common sector of an approximate central involution.
The two copies will use the same sector, whichever has the larger mass. -/
namespace MIPStar.Connes.BlockBias

open Square ThomGame.Analysis Matrix
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b η : ℝ} {V x : U d} {W y : U k}

theorem choose (T : Rect d k) (V : U d) :
    ∃ u : U d, (u = V ∨ u = -V) ∧ size T ≤ size (T + L u T) := by
  by_cases h : size T ≤ size (T + L V T)
  · exact ⟨V,.inl rfl,h⟩
  refine ⟨-V,.inr rfl,?_⟩
  rw [L_neg]
  have c := rectHSNorm_add_le 1 (T + L V T) (T + -(L V T))
  rw [show T + L V T + (T + -(L V T)) = (2:ℂ) • T by rw [two_smul]; abel,
      rectHSNorm_smul,show ‖(2:ℂ)‖ = 2 by norm_num] at c
  unfold size at h ⊢
  linarith

theorem retain (h : AtVec T a x V) {p : U d} {u : U k} (m : Step b T T p u) :
    AtVec (T + L p T) (a+(a+2*b)) x V := by
  have g := h.right m
  rw [AtVec,L_mul,L_mul] at g
  simp only [AtVec,L,Matrix.mul_add]
  exact Square.Close.add h g

theorem slide {u : U d} (h : Step a T T x y) (g : AtVec T b (x*u) (u*x)) :
    Step (a+(b+a)) (T + L u T) (T + L u T) x y := by
  rw [AtVec,L_mul,L_mul] at g
  have z := g.trans (Square.Close.L h u)
  rw [LR] at z
  rw [Step,L,R,Matrix.mul_add,Matrix.add_mul]
  exact Square.Close.add h z

theorem eigen {u : U d} (g : AtVec T a (u*u) 1) :
    AtVec (T + L u T) a u 1 := by
  rw [AtVec,L_mul,L_one] at g
  have j := (Square.Close.refl (L u T)).add g
  rw [zero_add,add_comm (L u T) T] at j
  rw [AtVec,L_one,L,Matrix.mul_add]
  exact j

theorem price {a b c : ℝ} (p : a ≤ b) (q : 0 ≤ b) (r : 0 ≤ c) (w : c ≤ 8) :
    c*a ≤ 8*b := mul_le_mul_of_nonneg_left p r |>.trans (mul_le_mul_of_nonneg_right w q)

#print axioms slide

end
end MIPStar.Connes.BlockBias
