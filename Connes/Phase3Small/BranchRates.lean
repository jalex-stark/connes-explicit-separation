import Connes.Phase3Small.BranchDelivery

namespace MIPStar.Connes.Phase3Small.Mask
open Square Matrix
open Double (Test Slot marks yes)
open Mux (Meter)
open Nine (read_pull twice)
open Aligned (marks_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}

structure Delivered (p : Mask) (c : Test) (T : Rect d k) (δ : ℝ) where
  a : Slot → Meter I d
  b : Slot → Meter I k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot), p.usable u v → ∀ (f : I → A) (g : I → B) (a₀ : A) (b₀ : B),
    (∀ i j, f i = a₀ → g j = b₀ → c u v i j = false) →
    size (((a u).post f).P a₀*T*((b v).post g).P b₀) ≤ δ

structure Rich (w : Mask) (c : Test) (T : Rect d k) (δ : ℝ) extends Delivered w c T (846*δ) where
  nonneg : 0 ≤ δ
  agrees : ∀ (u v : Slot), w.usable u v → ∀ (f g : I → I),
    (∀ i j, c u v i j = true → f i = g j) → ∀ x : I,
    Square.Close (902*δ) (((a u).post f).P x*T) (T*((b v).post g).P x)

def gain : Tier → ℝ | .general => 51/50 | .seven => 18/25 | .eight => 51/100

theorem gain_pos (τ : Tier) : 0 ≤ gain τ := by cases τ <;> norm_num [gain]

theorem rate_ok (τ : Tier) (h : 0 ≤ δ) :
    drift (τ.shift * δ) (τ.select * δ) (τ.change * δ) + 3*(30*δ) ≤ 846*(gain τ*δ) ∧
    drift (τ.shift * δ) (τ.select * δ) (τ.change * δ) + 5*(30*δ) ≤ 902*(gain τ*δ) := by
  cases τ <;> constructor <;>
    norm_num [Tier.shift,Tier.select,Tier.change,gain,drift,Gauge.cost] <;> linarith only [h]

variable {s : Aligned w.p c T δ} (t : Deep w s) (r : w.p.Centers) (paths : w.Paths r)
    {τ : Tier} (f₀ : Fits r τ) (l : Transfer (s.gauge r f₀))
include t paths

def weighted : Rich w c l.state (gain τ*δ) where
  a u := l.left (w.p.w.row u.1,u.2) ((s.p u.1).post Prod.snd)
  b v := l.right (w.p.w.col v.1,v.2) ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) (mul_nonneg (gain_pos τ) s.pos)
  nonneg := mul_nonneg (gain_pos τ) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Transfer.left,Transfer.right,read_pull,read_pull]
    apply le_trans _ (rate_ok τ s.pos).1
    apply l.send _ _ h.1.2 _ _ a b (mul_nonneg (by norm_num) s.pos)
    rw [twice,twice]
    exact local_bound t r paths u v h f g a b z
  agrees := by
    intro u v h f g eq x
    rw [marks_post _ f x, marks_post _ g x,Transfer.left,Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (rate_ok τ s.pos).2
    apply l.relay _ _ _ _ h.1.2 true (mul_nonneg (by norm_num) s.pos)
    intro a b n
    rw [twice,twice]
    apply local_bound t r paths u v h
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro t
    exact n (hi.symm.trans ((congrArg (marks x) (eq i j t)).trans hj))

#print axioms weighted
end
end MIPStar.Connes.Phase3Small.Mask
