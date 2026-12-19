import Connes.Phase3Wing.NacreStage0
import Connes.Phase3Wing.NacreTrace
import Connes.Phase3Wing.VeinAssemble

/-! Bits 39 and 55 survive the first activation. Bound their mirrors
directly from the initial-layer anticommutator before assembling all
the observations on the original state. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Cross Prism
open Lace
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 60 k} {X : Fin 97 → Obs d}
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

theorem data (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) :
    Trace T Q δ ∧ Nonempty (Registers T Q (57000*δ)) := by
  have base : Layer scheme find 0 T X Q (12/5*(5/12*δ)) := by
    rw [show 12/5*(5/12*δ) = δ by ring]
    exact layer_zero good (straight n ev)
  obtain ⟨g,h⟩ := Vein.lower good base 0 (by decide)
  have a : Raw T Q X scheme (12/5*(5/12*δ)) := by
    rw [show 12/5*(5/12*δ) = δ by ring]
    exact Clip.read_raw ev
  have m := base16 g h a
  have s := right_anti (0,1) (16,0) m
  have w (i : Fin 60) (e : (find i).stage ≤ 0) : standin Q find 0 0 i = Q i := if_pos e
  simp only [Clip.read,w 0 (by decide),w 16 (by decide)] at s
  have raw := Clip.read_raw ev
  have u := weight_transfer (active_proj (X 61)) (active_proj (X 20))
    (Clip.proj Q (0,1)) (Clip.proj Q (16,0)) (raw 61).key (raw 20).key
  have t := u.trans s
  have l := port ((raw 61).tests (39,0) (by decide)) (Clip.proj Q _) (yes_proj (Q 39))
  have b := port ((raw 20).tests (39,0) (by decide)) (Clip.proj Q _) (yes_proj (Q 39))
  rw [← seen_sum (X 61) 0,← seen_sum (X 20) 0] at t
  obtain ⟨P,p,c⟩ := Balance.activate l b n (yes_proj (Q 39)) t
  have cp : Copy T (yes (Q 39)) (57000*δ) := ⟨P,p,c.mono (by linarith only [n])⟩
  have observed : Trace T Q δ := by
    have z := trace g h a (by rw [show 136800*(5/12*δ) = 57000*δ by ring]; exact cp)
    rwa [show 12/5*(5/12*δ) = δ by ring] at z
  have ca := (raw 81).tests (55,0) (by decide)
  have cb := (raw 22).tests (55,0) (by decide)
  have v := weight_transfer (active_proj (X 81)) (active_proj (X 22))
    (Clip.proj Q (1,1)) (Clip.proj Q (37,1)) ca.key cb.key
  have t := v.trans (observed.a37t1 1 1)
  rw [← seen_sum (X 81) 0,← seen_sum (X 22) 0] at t
  obtain ⟨H,r,o⟩ := Balance.activate (port ca (Clip.proj Q _) (yes_proj (Q 55)))
    (port cb (Clip.proj Q _) (yes_proj (Q 55))) n (yes_proj (Q 55)) t
  refine ⟨observed,?_⟩
  · have z := Balance.rung good seed ev n
    have all : ∀ i : Fin 60, i = 39 ∨ i = 55 ∨ (find i).stage ≤ 1 := by decide
    have copies (i : Fin 60) : Copy T (yes (Q i)) (57000*δ) := by
      rcases all i with rfl|rfl|j
      · exact cp
      · exact ⟨H,r,o.mono (by linarith only [n])⟩
      obtain ⟨R,y,t⟩ := z.copy i j
      exact ⟨R,y,t.mono (by linarith)⟩
    unfold Copy at copies
    choose f v u using copies
    exact ⟨by positivity,f,v,u⟩

variable {i : Fin 97} {x y : Pin 60}
theorem tagged (h : Raw T Q X scheme δ) (g : Registers T Q (57000*δ))
    (a : x.1 = (scheme i).key.1) (b : Clip.tagged (scheme i) y.1 = true) :
    Near T (Clip.read Q x) (Clip.read Q y) (21112*δ) := by
  obtain ⟨t,c,r⟩ := List.any_eq_true.mp b
  have z : Near T (Clip.read Q (scheme i).key) (Clip.read Q t) (21112*δ) :=
    (Graft.near ((h i).tests _ c) (Clip.proj Q _) (Clip.proj Q _)
      (g.left_proj t) (g.agree t)).mono (by linarith only [g.nonneg])
  exact ((z.change a).flip.change (beq_iff_eq.mp r).symm).flip

theorem near (h : Raw T Q X scheme δ) (g : Registers T Q (57000*δ))
    (p : linked (scheme i) x.1 y.1 = true) : Near T (Clip.read Q x) (Clip.read Q y) (21112*δ) := by
  simp only [linked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at p
  rcases p with ⟨a,b⟩ | ⟨a,b⟩
  · exact Nacre.tagged h g a b
  · exact (Nacre.tagged (x:=y) (y:=x) h g a b).flip

#print axioms data
#print axioms near
end
end MIPStar.Connes.Phase3Wing.Nacre
