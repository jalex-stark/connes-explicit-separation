import Connes.Phase3Wing.Reflect

/-! Turn two complementary tests into a parity relation in either
order. Project the sum of their estimates onto the third letter once.
This uses the larger (inferred) error just once. -/
namespace MIPStar.Connes.Phase3Wing.Foil
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {A B C : M k} {α β γ η : ℝ}
  {Q : Clip.Bits w k} {a b c : Fin w}
set_option maxHeartbeats 1700000

theorem complementary (e : Square.Close α (T*A*B) (T*A*C)) :
    Square.Close α (T*A*(1-B)) (T*A*(1-C)) := by
  rw [Square.Close,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,sub_sub_sub_cancel_left]
  exact e.symm

theorem swap (c : IsStarProjection C)
    (f : Square.Close α (T*A*B) (T*A*C))
    (g : Square.Close β (T*(1-A)*B) (T*(1-A)*(1-C)))
    (h : Square.Close γ (T*A*B) (T*B*A)) :
    Square.Close (2*α+β+γ) (T*B*A) (T*B*C) := by
  have z := (f.add g).rproj c
  rw [← Matrix.add_mul _ _ B,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one,Matrix.add_mul _ _ C,
    Matrix.mul_assoc _ C C,Matrix.mul_assoc _ (1-C) C,c.isIdempotentElem.eq,
    show (1-C)*C = 0 by rw [sub_mul,one_mul,c.isIdempotentElem.eq,sub_self],
    Matrix.mul_zero,add_zero] at z
  exact ((h.symm.trans f).trans z.symm).mono (by linarith only)

structure Parity (T : Rect d k) (A B C : M k) (η : ℝ) : Prop where
  yes : Square.Close η (T*A*B) (T*A*C)
  no : Square.Close η (T*(1-A)*B) (T*(1-A)*(1-C))

theorem pair (c : IsStarProjection C)
    (f : Square.Close α (T*A*B) (T*A*C))
    (g : Square.Close β (T*(1-A)*B) (T*(1-A)*(1-C)))
    (h : Square.Close γ (T*A*B) (T*B*A))
    (a : α ≤ η) (b : β ≤ η) (r : 2*α+β+γ ≤ η) :
    Parity T A B C η ∧ Parity T B A C η := by
  refine ⟨⟨f.mono a,g.mono b⟩,⟨(Foil.swap c f g h).mono r,?_⟩⟩
  have v := complementary g
  rw [sub_sub_cancel] at v
  have u : Square.Close γ (T*A*(1-B)) (T*(1-B)*A) := by
    rw [Square.Close,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,sub_sub_sub_cancel_left]
    exact h.symm
  apply Square.Close.mono _ r
  apply Foil.swap c.one_sub (complementary f) _ u
  rw [sub_sub_cancel]
  exact v

theorem Parity.snd (h : Parity T A B C η) : Parity T A (1-B) (1-C) η :=
  ⟨complementary h.yes,complementary h.no⟩

theorem Parity.fst (h : Parity T A B C η) : Parity T (1-A) B (1-C) η := by
  refine ⟨h.no,?_⟩
  rw [sub_sub_cancel,sub_sub_cancel]
  exact h.yes

def Law (T : Rect d k) (Q : Clip.Bits w k) (a b c : Fin w) (η : ℝ) :=
  Parity T (Clip.read Q (a,0)) (Clip.read Q (b,0)) (Clip.read Q (c,0)) η

theorem law (x y : Bool)
    (h : Parity T (Clip.read Q (a,Trit.bit x)) (Clip.read Q (b,Trit.bit y))
      (Clip.read Q (c,Trit.bit (x ^^ y))) η) : Foil.Law T Q a b c η := by
  unfold Foil.Law
  cases x <;> cases y
  · exact h
  · have t := h.snd
    change Parity T _ (1-(1-Clip.read Q (b,0))) (1-(1-Clip.read Q (c,0))) _ at t
    rw [sub_sub_cancel,sub_sub_cancel] at t
    exact t
  · have t := h.fst
    change Parity T (1-(1-Clip.read Q (a,0))) _ (1-(1-Clip.read Q (c,0))) _ at t
    rw [sub_sub_cancel,sub_sub_cancel] at t
    exact t
  · have t := h.fst.snd
    change Parity T (1-(1-Clip.read Q (a,0))) (1-(1-Clip.read Q (b,0)))
      (1-(1-Clip.read Q (c,0))) _ at t
    rw [sub_sub_cancel,sub_sub_cancel,sub_sub_cancel] at t
    exact t

theorem select (x y : Bool) (h : Foil.Law T Q a b c η) :
    Square.Close η
      (T*Clip.read Q (a,Trit.bit x)*Clip.read Q (b,Trit.bit y))
      (T*Clip.read Q (a,Trit.bit x)*Clip.read Q (c,Trit.bit (x ^^ y))) := by
  unfold Foil.Law at h
  cases x <;> cases y
  · exact h.yes
  · exact h.snd.yes
  · exact h.no
  · have e := complementary h.no
    rw [sub_sub_cancel] at e
    exact e

#print axioms pair
#print axioms select
end
end MIPStar.Connes.Phase3Wing.Foil
