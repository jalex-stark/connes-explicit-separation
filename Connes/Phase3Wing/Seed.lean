import Connes.Phase3Wing.Center
import Connes.Phase3Wing.EarlyPass

/-! Exact charges in the initial exchange and its extension to the
third element of a row. This is needed only for the temporary mirrors. -/
namespace MIPStar.Connes.Phase3Wing.Balance
open Matrix AltPort Square Trit Clip Cross Prism
noncomputable section
set_option maxHeartbeats 1800000
variable {d k w : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r : Pin w}

theorem exchange {a b c e j : U d} {v : U k}
    (q : AtVec T (12608*δ) ((a*b)*(c*e)) (-j))
    (p : AtVec T (12608*δ) ((a*c)*(b*e)) j)
    (m : Step (80*δ) T T e v) :
    AtVec T (25376*δ) (b*c) (-(c*b)) := by
  have z := (q.trans p.neg.symm).left a⁻¹
  rw [prod_neg,mul_assoc a,mul_assoc a,inv_mul_cancel_left,
    inv_mul_cancel_left,← mul_assoc,← mul_assoc c,← neg_prod] at z
  exact (z.cancel_right m).mono (by linarith only)

theorem magic_anti {a b c d e f h i j : Pin w}
    (r : Row g a b c) (s : Row g d e f) (t : Row g h i j)
    (l : Row g a d h) (m : Row g b e i) (z : Row g c f (flip j)) :
    Slide T (25376*δ) (g.u b) (g.u d) true := by
  have p := combine_four l.first m.first t.first (g.mirrored b) (g.mirrored e)
  have k := z.first
  rw [Registers.flipped] at k
  have q := combine_four r.first s.first k (g.mirrored d) (g.mirrored e)
  exact Balance.exchange q p (g.mirrored e)

theorem extend_anti {u : Pin w} (h : Row g p q r)
    (c : Slide T (2048*δ) (g.u u) (g.u p) false)
    (d : Slide T (25376*δ) (g.u u) (g.u q) true) :
    Slide T (35936*δ) (g.u u) (g.u r) true := by
  have t := Slide.append c d (g.mirrored q)
  rw [show (false ^^ true) = true by decide] at t
  have v := h.first.right (g.mirrored u)
  have a := h.first.symm.left (g.u u)
  exact ((a.trans t).trans v.neg).mono (by linarith only)

variable {l : ℕ} {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

def Early (s : Scheme l w) (f : Plan l w) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} (g : Registers T Q δ),
    Verified g (cut s f 0) → ∀ y i j p q, f y = Lens.pair i j p q 1 →
      Slide T (35936*δ) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true

theorem rung (v : valid s f = true) (c : Early s f) (ev : Actual s T X Q δ)
    (h : 0 ≤ δ) : Layer s f 1 T X Q (644*δ) := by
  have e := layer_zero v (straight h ev)
  have raw := ev.mono (show δ ≤ 644*δ by linarith)
  refine ⟨by positivity,raw.cut v _,fun y _ => raw.test y,?_⟩
  intro y hy
  by_cases old : (f y).stage ≤ 0
  · obtain ⟨P,p,s⟩ := e.copy y old
    exact ⟨P,p,s.mono (by linarith)⟩
  obtain ⟨i,j,p,q,g⟩ := new_pair (show (f y).stage = 1 by omega)
  have a := Clip.read_raw ev
  have b (u : Fin l) : (f (s u).key.1).stage ≤ 0 := (valid.base v u).le
  obtain ⟨l,u⟩ := Layer.obtain_model v e _ (b i)
  have m := c _ u _ _ _ _ _ g
  have z := right_anti (s i).key (s j).key m
  simp only [Clip.read,standin,if_pos (b i),if_pos (b j)] at z
  have x := weight_transfer (active_proj (X i)) (active_proj (X j))
    (Clip.proj Q (s i).key) (Clip.proj Q (s j).key) (e.raw i).key (e.raw j).key
  have u := x.trans z
  have r := valid.good v y
  rw [g,covers,Bool.and_eq_true,Bool.and_eq_true] at r
  have k := tested_port p ((a i).tests _ (of_decide_eq_true r.1.1))
    (Clip.proj Q _) (yes_proj (Q y))
  have b := tested_port q ((a j).tests _ (of_decide_eq_true r.1.2))
    (Clip.proj Q _) (yes_proj (Q y))
  rw [← seen_sum (X i) p,← seen_sum (X j) q] at u
  obtain ⟨P,r,x⟩ := Balance.activate k b h (yes_proj (Q y)) u
  exact ⟨P,r,x.mono (by linarith)⟩

#print axioms magic_anti
#print axioms rung
end
end MIPStar.Connes.Phase3Wing.Balance
