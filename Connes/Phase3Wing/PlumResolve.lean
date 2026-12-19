import Connes.Phase3Wing.VeinSettle
import Connes.Phase3Wing.PlumFrames

/-! Read the nine partial parity relations and discharge every extra
conditional request. All index-side incidences reduce directly. -/
namespace MIPStar.Connes.Phase3Wing.Plum
open Square Prism Matrix AltPort Trit Clip Cross Vein
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 60 k}
  {X : Fin 98 → Obs d} {g : Registers T Q (84000*δ)}
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

section
open Prism Vein
variable {X : Fin 98 → Obs d} {Q : Clip.Bits 60 k}
  {g : Registers T Q (84000*δ)} {a b c : Fin 60}

theorem triple (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (i : Fin 98) (x y : Bool) (u : Foil.Law T Q a b c (23000000*δ))
    (t : linked (cut scheme primer 1 i) a b = true)
    (j : (primer a).stage ≤ 1) (l : (primer b).stage ≤ 1) :
    Ready g ⟨(a,Trit.bit x),[(b,Trit.bit y),(c,Trit.bit (x ^^ y))]⟩ := by
  have e := Balance.rung primer_valid Plum.seed ev n
  obtain ⟨z,h⟩ := Layer.obtain_model primer_valid e 0 (by decide)
  have cop (p : Pin 60) (r : (primer p.1).stage ≤ 1) : Copy T (Clip.read Q p) (644*δ) := by
    have c := z.agree p
    simp only [Clip.read,standin,if_pos r] at c
    exact ⟨_,z.left_proj p,c⟩
  have v := h.near (a,Trit.bit x) (b,Trit.bit y) i t
  simp only [Clip.read,standin,if_pos j,if_pos l] at v
  exact Vein.ready g (Foil.select x y u) n (cop _ j) (cop _ l) v

end

theorem shared_pair (g : Registers T Q (84000*δ)) (n : 0 ≤ δ) (m : Frames T Q δ) (i : K) :
    Vein.Ready g ⟨(0,i),[(37,0)]⟩ := by
  have h : Near T (Clip.read Q (0,i)) (Clip.read Q (37,0)) (30000*δ) := m.shared.change rfl
  obtain ⟨z,v,b⟩ := Graft.build (by positivity) (g.left_proj (0,i)) (g.left_proj (37,0))
    (Clip.proj Q _) (Clip.proj Q _) (g.agree _) (g.agree _) h
  refine ⟨z,⟨b.mono (by linarith only [n]),?_⟩,b⟩
  intro q a
  simp only [List.mem_singleton] at a
  subst q
  exact ⟨b.mono (by linarith only [n]),v.on.trans (by linarith only [n]),v.off.trans (by linarith only [n])⟩

theorem finish (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (g : Registers T Q (84000*δ)) : ∀ i, Ready g (extra i) := by
  have f := frames ev n
  have k4 := Plum.phases ev n g 5 10 11 1 false false 46 12
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (1,5) (by decide)) (f.direct (1,10) (by decide)) (by norm_num) (by decide) (by decide)
  have k7 := Plum.phases ev n g 3 14 15 2 false false 36 31
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (2,3) (by decide)) f.q14 (by norm_num) (by decide) (by decide)
  have k10 := Plum.phases ev n g 19 4 20 2 false false 58 60
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (2,19) (by decide)) (f.direct (2,4) (by decide)) (by norm_num) (by decide) (by decide)
  have k11 := Plum.phases ev n g 21 5 22 1 true true 63 64
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (1,21) (by decide)) (f.direct (1,5) (by decide)) (by norm_num) (by decide) (by decide)
  have k16 := Plum.phases ev n g 30 3 29 1 true true 77 15
    rfl (by decide) (by decide) rfl rfl (by decide)
    f.turn (f.direct (1,3) (by decide)) (by norm_num) (by decide) (by decide)
  have k22 := Plum.phases ev n g 37 5 38 1 false false 88 22
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (1,37) (by decide)) (f.direct (1,5) (by decide)) (by norm_num) (by decide) (by decide)
  have k23 := Plum.phases ev n g 40 16 39 0 true true 93 3
    rfl (by decide) (by decide) rfl rfl (by decide)
    f.left f.q16 (by norm_num) (by decide) (by decide)
  have k36 := Plum.phases ev n g 30 10 49 1 false false 76 23
    rfl (by decide) (by decide) rfl rfl (by decide)
    f.turn (f.direct (1,10) (by decide)) (by norm_num) (by decide) (by decide)
  have k45 := Plum.phases ev n g 37 18 55 1 true true 89 19
    rfl (by decide) (by decide) rfl rfl (by decide)
    (f.direct (1,37) (by decide)) (f.direct (1,18) (by decide)) (by norm_num) (by decide) (by decide)
  intro i
  fin_cases i
  · exact Plum.triple ev n 46 false false k4.2 rfl (by decide) (by decide)
  · exact Plum.triple ev n 46 true true k4.2 rfl (by decide) (by decide)
  · exact Plum.triple ev n 36 true false k7.1 rfl (by decide) (by decide)
  · exact Plum.triple ev n 58 true false k10.1 rfl (by decide) (by decide)
  · exact Plum.triple ev n 63 false false k11.1 rfl (by decide) (by decide)
  · exact Plum.triple ev n 77 false false k16.2 rfl (by decide) (by decide)
  · exact Plum.triple ev n 77 true true k16.2 rfl (by decide) (by decide)
  · exact Plum.triple ev n 88 true true k22.1 rfl (by decide) (by decide)
  · exact Plum.triple ev n 93 false false k23.1 rfl (by decide) (by decide)
  · exact Plum.triple ev n 76 false false k36.2 rfl (by decide) (by decide)
  · exact Plum.triple ev n 76 true true k36.2 rfl (by decide) (by decide)
  · exact Plum.triple ev n 89 false false k45.1 rfl (by decide) (by decide)
  · exact shared_pair g n f 0
  · exact shared_pair g n f 1

#print axioms finish
end
end MIPStar.Connes.Phase3Wing.Plum
