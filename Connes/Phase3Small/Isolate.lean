import Connes.Phase3Small.Align

/-! Uniqueness of the matching pair means at least one class is a
singleton. Intersect each side with the matching sign and apply one
bit transfer to remove the other class. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Mux (Meter)
open Double (Test bitA bitB Slot)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

theorem isolate (P : Meter I d) {A : Type} [Fintype A] [DecidableEq A]
    (f : I → A) (a : I) (h : ∀ i, f i = f a → i = a) :
    (P.post f).P (f a) = P.P a := by
  change P.bunch f (f a) = _
  unfold Meter.bunch
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ n
    exact if_neg (fun e => n (h i e))
  · simp

theorem both (P : Meter I d) (Q : Meter I k) (f g : I → Label) (u v : Bits) (a b : I)
    (e : u a = v b)
    (h : ∀ i j, f i = f a → g j = g b → u i = v j → i = a ∧ j = b)
    (t : Square.Close δ ((P.post u).P (u a)*T) (T*(Q.post v).P (u a))) :
    Square.Close δ (P.P a*T*Q.P b) ((P.post f).P (f a)*T*(Q.post g).P (g b)) := by
  have left : (P.post f).P (f a) * (P.post u).P (u a) = P.P a := by
    rw [Nine.both]
    apply isolate P (fun i => (f i,u i)) a
    intro i hi
    obtain ⟨x,y⟩ := Prod.mk.inj hi
    exact (h i b x rfl (y.trans e)).1
  have right : (Q.post v).P (u a) * (Q.post g).P (g b) = Q.P b := by
    rw [e,Nine.both]
    apply isolate Q (fun j => (v j,g j)) b
    intro j hj
    obtain ⟨x,y⟩ := Prod.mk.inj hj
    exact (h a j rfl y (e.trans x.symm)).2
  have r := (t.lproj ((P.post f).proj (f a))).rproj ((Q.post g).proj (g b))
  rw [← Matrix.mul_assoc,left,← Matrix.mul_assoc _ T,Matrix.mul_assoc _ ((Q.post v).P _),right] at r
  by_cases w : ∀ i, f i = f a → i = a
  · rw [isolate P f a w] at r ⊢
    exact r.symm
  push Not at w
  obtain ⟨i,fi,ia⟩ := w
  have y : ∀ j, g j = g b → j = b := by
    intro j gj
    by_contra jb
    have a₁ : u i ≠ v b := fun z => ia (h i b fi rfl z).1
    have b₁ : u a ≠ v j := fun z => jb (h a j rfl gj z).2
    have z : u i = v j := by
      rw [← e] at a₁
      exact (by decide : ∀ i a j : Bool, i ≠ a → a ≠ j → i = j) _ _ _ a₁ b₁
    exact ia (h i j fi gj z).1
  rw [isolate Q g b y] at r ⊢
  exact r

namespace Aligned
variable (s : Aligned p c T δ) (r : p.Centers)

theorem exact_pair (u v : Slot) (h : p.usable u v) :
    Square.Close (27*δ)
      (((s.square r).p (p.w.row u.1)).P u.2 * T * ((s.square r).q (p.w.col v.1)).P v.2)
      ((report (s.p u.1) (p.left u.1)).P (p.left u.1 u.2) *
        T * (report (s.q v.1) (p.right v.1)).P (p.right v.1 v.2)) := by
  let P := (s.p (r.x (p.w.row u.1))).post Prod.fst
  let Q := (s.q (r.y (p.w.col v.1))).post Prod.fst
  have t := s.along _ _ (r.cells (p.w.row u.1) (p.w.col v.1)) (bitA (p.w.col v.1) u.2)
  rw [r.rx,r.cy] at t
  have x := both P Q (p.left u.1) (p.right v.1) (bitA (p.w.col v.1))
    (bitB (p.w.col v.1) (p.w.row u.1)) u.2 v.2 h.1.2 h.2 t
  exact (x.trans (s.replace r u.1 v.1 u.2 v.2)).mono (by linarith)

#print axioms exact_pair
end Aligned
end
end MIPStar.Connes.Phase3Small
