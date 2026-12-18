module

public import Connes.DoubleCenter
public import Connes.WideOrigin

@[expose] public section
/-! DOUBLE §3. Transport both remaining payload events at any
reachable pair. The two moves are common to all question pairs. -/
namespace MIPStar.Connes.Double
open Square Matrix
open Duo (Site edge)
open Mux (Meter)
open Nine (read_pull twice)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Roles} {c : Test}

structure Delivered (w : Roles) (c : Test) (T : Rect d k) (δ : ℝ) where
  p : Slot → Meter I d
  q : Slot → Meter I k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot), reach w u v → ∀ (f : I → A) (g : I → B) (a : A) (b : B),
    (∀ i j, f i = a → g j = b → c u v i j = false) →
    size (((p u).post f).P a*T*((q v).post g).P b) ≤ δ

namespace Middle
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Middle w c T δ) (r : Reps w) (l : Lift (s.magic r))

theorem raw (x y : Site) (h : edge x y) (i j : I)
    (f : I → A) (g : I → B) (a : A) (b : B)
    (z : ∀ u v, f u = a → g v = b → c (x,i) (y,j) u v = false) :
    size (((s.p x).post (f ∘ Prod.snd)).P a *
      (((s.p x).post Prod.fst).P i * T * ((s.q y).post Prod.fst).P j) *
      ((s.q y).post (g ∘ Prod.snd)).P b) ≤ δ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (((s.q y).post _).P b),
    Nine.both,Nine.both]
  apply s.hit _ _ h
  rintro ⟨e,u⟩ ⟨m,v⟩ k l
  simp only [Prod.mk.injEq,Function.comp_apply] at k l
  obtain ⟨ky,rfl⟩ := k
  obtain ⟨rfl,hz⟩ := l
  simp only [test,z _ _ ky hz,Bool.and_false]

def inside : Delivered w c l.state (176934*δ) where
  p u := l.left (w.row u.1,u.2) ((s.p u.1).post Prod.snd)
  q v := l.right (w.col v.1,v.2) ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Lift.left,Lift.right,read_pull,read_pull]
    apply le_trans _ (show 920*(192*δ) + 6*(49*δ) ≤ 176934*δ by linarith)
    apply l.send _ _ h.2 _ _ a b (mul_nonneg (by norm_num) s.pos)
    rw [twice,twice]
    have t := (((s.replace r u.1 v.1 u.2 v.2).lproj
      (((s.p u.1).post (f ∘ Prod.snd)).proj a)).rproj
        (((s.q v.1).post (g ∘ Prod.snd)).proj b)).bound
    apply t.trans
    have m := s.raw u.1 v.1 h.1 u.2 v.2 f g a b z
    linarith only [m]

#print axioms inside
end Middle

theorem lift_exists {ε : ℝ} (g : Magic T ε) (ht : size T = 1) (he : 256*ε ≤ 1) :
    Nonempty (Lift g) := by
  obtain ⟨m⟩ := Wide.available g
  exact ⟨⟨m,Wide.origin g ht he⟩⟩

#print axioms lift_exists
end
end MIPStar.Connes.Double
