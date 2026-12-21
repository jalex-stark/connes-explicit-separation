import Deprecated.Connes.Phase3Wing.Layer

/-! The magic square controls the three mirrors needed while proving
the final directions. Buy just these mirrors at their direct price. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k l w : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}
set_option maxHeartbeats 1400000

def Early (s : Scheme l w) (f : Plan l w) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} (g : Registers T Q δ),
    Verified g (cut s f 0) → ∀ y i j p q, f y = Lens.pair i j p q 1 →
      Slide T (131072*δ) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true

theorem rung (v : valid s f = true) (c : Early s f) (ev : Actual s T X Q δ)
    (h : 0 ≤ δ) : Layer s f 1 T X Q (8192*δ) := by
  have e := layer_zero v (straight h ev)
  have raw := ev.mono (show δ ≤ 8192*δ by linarith)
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
  obtain ⟨P,r,x⟩ := activate k b h (yes_proj (Q y)) u
  exact ⟨P,r,x.mono (by linarith)⟩

theorem anti_first {i j : Fin w} {g : Registers T Q δ} {Q' : Clip.Bits w k}
    {η a : ℝ} {z : Registers T Q' η}
    (c : Q i = Q' i) (b : Q j = Q' j)
    (m : Slide T a (g.u (i,0)) (g.u (j,0)) true) :
    Slide T (320*δ+a+320*η) (z.u (i,0)) (z.u (j,0)) true := by
  have e := (g.mirrored (i,0)).comp (g.mirrored (j,0))
  have f := (g.mirrored (j,0)).comp (g.mirrored (i,0))
  have l := (z.mirrored (i,0)).comp (z.mirrored (j,0))
  have r := (z.mirrored (j,0)).comp (z.mirrored (i,0))
  have e₁ : Registers.v Q (i,0) = Registers.v Q' (i,0) := by
    apply Subtype.ext
    rw [Registers.v,Registers.v,sign_val,sign_val]
    simp only [Clip.read,c]
  have e₂ : Registers.v Q (j,0) = Registers.v Q' (j,0) := by
    apply Subtype.ext
    rw [Registers.v,Registers.v,sign_val,sign_val]
    simp only [Clip.read,b]
  rw [e₁,e₂] at e f
  rw [Slide,AtVec,twist,if_pos rfl,L_neg] at m ⊢
  exact (((Square.Close.trans l (Square.Close.symm e)).trans m).trans
    (Square.Close.trans f (Square.Close.symm r)).neg).mono (by linarith)

#print axioms rung
#print axioms anti_first
end
end MIPStar.Connes.Phase3Wing
