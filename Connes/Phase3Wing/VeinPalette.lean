import Connes.Phase3Wing.VeinEvidence
import Connes.Phase3Wing.Layer
import Connes.Prism.Shift
import Connes.Phase3Wing.Center

/-! A common price for comparisons of both activation groups, with
each comparison proved from the original rectangular measurements. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Trit Clip Prism Cross BlockWing
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {d k l w m : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w} {g : Registers T Q δ}

def Charges (s : Scheme l w) (f : Plan l w) (m : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} {X : Fin l → Obs d}
    (z : Fin w) (g : Registers T (standin Q f 0 z) δ), Evidence g (cut s f 0) →
      Scope s f 0 (wide g) X → Raw T Q X s (12/5*δ) →
        ∀ y i j p q, f y = Lens.pair i j p q (m+1) →
          Slide T (15900000*δ) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true

theorem confirm {xs : List (Fin w × Fin w)} (a : planned s f m xs = true)
    (e : ∀ p ∈ xs, Slide T (15900000*δ) (g.u (p.1,0)) (g.u (p.2,0)) true) :
    ∀ y i j b c, f y = Lens.pair i j b c (m+1) →
      Slide T (15900000*δ) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true := by
  intro y i j b c h
  have k := List.all_eq_true.mp a y (by simp)
  simp [h] at k
  exact e ((s i).key.1,(s j).key.1) k

theorem next_mirror (v : valid s f = true) (e : Layer s f 0 T X Q δ)
    (raw : Actual s T X Q δ) (c : Charges s f m)
    (y : Fin w) (h : (f y).stage = m+1) :
    Copy T (yes (Q y)) (84000*δ) := by
  obtain ⟨i,j,p,q,a⟩ := new_pair h
  have u := Clip.read_raw raw
  have b (x : Fin l) : (f (s x).key.1).stage ≤ 0 := (valid.base v x).le
  have e' : Layer s f 0 T X Q (12/5*(5/12*δ)) := by
    rwa [show 12/5*(5/12*δ) = δ by ring]
  have u' : Raw T Q X s (12/5*(5/12*δ)) := by
    rwa [show 12/5*(5/12*δ) = δ by ring]
  obtain ⟨l,g⟩ := lower v e' _ (b i)
  have o := BlockWing.from_rect v u' e'.nonneg
  have t := c _ l g ⟨standin_raw v e' _,o⟩ u' _ _ _ _ _ a
  have z := right_anti (s i).key (s j).key t
  simp only [Clip.read,standin,if_pos (b i),if_pos (b j)] at z
  have x := weight_transfer (active_proj (X i)) (active_proj (X j))
    (Clip.proj Q (s i).key) (Clip.proj Q (s j).key) (e.raw i).key (e.raw j).key
  have l := x.trans z
  have r := valid.good v y
  rw [a,covers,Bool.and_eq_true,Bool.and_eq_true] at r
  have k := tested_port p ((u i).tests _ (of_decide_eq_true r.1.1))
    (Clip.proj Q _) (yes_proj (Q y))
  have b := tested_port q ((u j).tests _ (of_decide_eq_true r.1.2))
    (Clip.proj Q _) (yes_proj (Q y))
  rw [← seen_sum (X i) p,← seen_sum (X j) q] at l
  obtain ⟨P,r,x⟩ := Balance.activate k b e.nonneg (yes_proj (Q y)) l
  exact ⟨P,r,x.mono (by linarith only [e.nonneg])⟩

theorem registers (v : valid s f = true) (a : Charges s f 0) (b : Charges s f 1)
    (done : complete f 2 = true) (h : 0 ≤ δ) (ev : Actual s T X Q δ) :
    ∃ g : Registers T Q (84000*δ), Verified g s := by
  have e := layer_zero v (straight h ev)
  have copies (y : Fin w) : Copy T (yes (Q y)) (84000*δ) := by
    have le : (f y).stage ≤ 2 :=
      of_decide_eq_true (List.all_eq_true.mp done y (by simp))
    by_cases old : (f y).stage ≤ 0
    · obtain ⟨P,p,s⟩ := e.copy y old
      exact ⟨P,p,s.mono (by linarith)⟩
    by_cases early : (f y).stage = 1
    · exact next_mirror v e ev a y early
    exact next_mirror v e ev b y (by omega)
  unfold Copy at copies
  choose A p u using copies
  exact ⟨⟨by positivity,A,p,u⟩,Cross.of_raw _ (Clip.read_raw (ev.mono (by linarith)))⟩

#print axioms next_mirror
#print axioms registers
end
end MIPStar.Connes.Phase3Wing.Vein
