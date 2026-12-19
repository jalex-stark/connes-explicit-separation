import Connes.Phase3Small.CompleteClass

/-! The second transport only claims rejected rectangles for slot
pairs carrying unique-completion certificates. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Duo (Site)
open Mux (Meter)
open Double (Letter Slot Test Lift)
open Nine (read_pull twice)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

structure Delivered (p : Frame) (c : Test) (T : Rect d k) (δ : ℝ) where
  a : Slot → Meter I d
  b : Slot → Meter I k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot), p.usable u v → ∀ (f : I → A) (g : I → B) (a₀ : A) (b₀ : B),
    (∀ i j, f i = a₀ → g j = b₀ → c u v i j = false) →
    size (((a u).post f).P a₀*T*((b v).post g).P b₀) ≤ δ

namespace Middle
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Middle p c T δ) (r : p.Centers) (l : Lift (s.magic r))

theorem raw (u v : Slot) (h : p.usable u v)
    (f : I → A) (g : I → B) (a : A) (b : B)
    (z : ∀ i j, f i = a → g j = b → c u v i j = false) :
    size (((s.p u.1).post (f ∘ Prod.snd)).P a *
      ((report (s.p u.1) (p.left u.1)).P (p.left u.1 u.2) *
        T * (report (s.q v.1) (p.right v.1)).P (p.right v.1 v.2)) *
      ((s.q v.1).post (g ∘ Prod.snd)).P b) ≤ δ := by
  rw [report,report,twice,twice,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (((s.q v.1).post _).P b), Nine.both,Nine.both]
  apply s.hit _ _ h.1.1
  rintro ⟨e,i⟩ ⟨m,j⟩ h₁ h₂
  simp only [Prod.mk.injEq,Function.comp_apply] at h₁ h₂
  rw [Frame.test,decide_eq_false_iff_not]
  rintro ⟨a',b',x,y,hx,q⟩
  obtain ⟨rfl,rfl⟩ := h.2 _ _ (x.trans h₁.2) (y.trans h₂.1) hx
  exact Bool.false_ne_true ((z i j h₁.1 h₂.2).symm.trans q)

/-- One bound for every payload comparison on a certified pair. -/
def inside : Delivered p c l.state (177510*δ) where
  a u := l.left (p.w.row u.1,u.2) ((s.p u.1).post Prod.snd)
  b v := l.right (p.w.col v.1,v.2) ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Lift.left,Lift.right,read_pull,read_pull]
    apply le_trans _ (show 920*(192*δ) + 6*(145*δ) ≤ 177510*δ by linarith)
    apply l.send _ _ h.1.2 _ _ a b (mul_nonneg (by norm_num) s.pos)
    rw [twice,twice]
    have t := (((s.complete r u v h).lproj
      (((s.p u.1).post (f ∘ Prod.snd)).proj a)).rproj
        (((s.q v.1).post (g ∘ Prod.snd)).proj b)).bound
    apply t.trans
    have m := s.raw u v h f g a b z
    linarith only [m]

#print axioms inside
end Middle
end
end MIPStar.Connes.Phase3Small
