module

public import Connes.DoubleLoss

@[expose] public section
/-! DOUBLE §1. The first lift transports any pair of inner events.
The inner tests at this stage apply only along outer edges. -/
namespace MIPStar.Connes.Double
open Square Matrix
open Duo (Site edge)
open Mux (Meter)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Roles} {c : Test}

structure Middle (w : Roles) (c : Test) (T : Rect d k) (δ : ℝ) where
  p : Site → Meter Letter d
  q : Site → Meter Letter k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Site), edge u v → ∀ (f : Letter → A) (g : Letter → B) (a : A) (b : B),
    (∀ i j, f i = a → g j = b → test w c u v i j = false) →
    size (((p u).post f).P a*T*((q v).post g).P b) ≤ δ

namespace Raw
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Raw w c T δ) (r : Lift s.magic)

theorem preimage (x j : J) (a b : I)
    (f : Letter → A) (g : Letter → B) (u : A) (v : B)
    (z : ∀ i l, f i = u → g l = v → test w c (x,a) (j,b) i l = false) :
    size (((s.p x).post (f ∘ Prod.snd)).P u *
      ((s.magic.p x).P a * T * (s.magic.q j).P b) *
      ((s.q j).post (g ∘ Prod.snd)).P v) ≤ δ := by
  change size (_ * (((s.p x).post Prod.fst).P a*T*((s.q j).post Prod.fst).P b) * _) ≤ _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (((s.q j).post _).P v),
    Nine.both,Nine.both]
  apply s.hit
  rintro ⟨i,y⟩ ⟨l,z'⟩ k h
  simp only [Prod.mk.injEq,Function.comp_apply] at k h
  obtain ⟨ky,rfl⟩ := k
  obtain ⟨rfl,hz⟩ := h
  simp only [check,z _ _ ky hz,Bool.and_false]

def middle : Middle w c r.state (29446*δ) where
  p u := r.left u ((s.p u.1).post Prod.snd)
  q v := r.right v ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Lift.left,Lift.right,read_pull,read_pull]
    apply le_trans _ (show 920*(32*δ) + 6*δ ≤ 29446*δ by linarith)
    apply r.send u v h _ _ a b s.pos
    rw [twice,twice]
    exact s.preimage u.1 v.1 u.2 v.2 f g a b z

#print axioms middle
end Raw
end
end MIPStar.Connes.Double
