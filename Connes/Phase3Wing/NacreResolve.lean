import Connes.Phase3Wing.NacrePhases

/-! The twelve partial rows and two omitted comparisons on the original state. The low
register cost suffices for both signs of every synthesized pair. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Cross Prism
open Lace
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 60 k}
  {X : Fin 97 → Obs d} {g : Registers T Q (84000*δ)} {a b c : Fin 60}
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

theorem triple (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (i : Fin 97) (x y : Bool) (u : Square.Close (23000000*δ)
      (T*Clip.read Q (a,Trit.bit x)*Clip.read Q (b,Trit.bit y))
      (T*Clip.read Q (a,Trit.bit x)*Clip.read Q (c,Trit.bit (x ^^ y))))
    (t : linked (cut scheme find 1 i) a b = true)
    (j : (find a).stage ≤ 1) (l : (find b).stage ≤ 1) :
    Vein.Ready g ⟨(a,Trit.bit x),[(b,Trit.bit y),(c,Trit.bit (x ^^ y))]⟩ := by
  have e := Balance.rung good seed ev n
  obtain ⟨z,h⟩ := Layer.obtain_model good e 0 (by decide)
  have cop (p : Pin 60) (r : (find p.1).stage ≤ 1) : Copy T (Clip.read Q p) (644*δ) := by
    have c := z.agree p
    simp only [Clip.read,standin,if_pos r] at c
    exact ⟨_,z.left_proj p,c⟩
  have v := h.near (a,Trit.bit x) (b,Trit.bit y) i t
  simp only [Clip.read,standin,if_pos j,if_pos l] at v
  exact Vein.ready g u n (cop _ j) (cop _ l) v

theorem shared_pair (g : Registers T Q (84000*δ)) (n : 0 ≤ δ) (m : Trace T Q δ) (i : K) :
    Vein.Ready g ⟨(0,i),[(37,0)]⟩ := by
  have h : Near T (Clip.read Q (0,i)) (Clip.read Q (37,0)) (30000*δ) := m.shared.change rfl
  obtain ⟨z,v,b⟩ := Graft.build (by positivity) (g.left_proj (0,i)) (g.left_proj (37,0))
    (Clip.proj Q _) (Clip.proj Q _) (g.agree _) (g.agree _) h
  refine ⟨z,⟨b.mono (by linarith only [n]),?_⟩,b⟩
  intro q a
  simp only [List.mem_singleton] at a
  subst q
  exact ⟨b.mono (by linarith only [n]),v.on.trans (by linarith only [n]),v.off.trans (by linarith only [n])⟩

theorem finish (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) (g : Registers T Q (84000*δ))
    (m : Trace T Q δ) (v : Registers T Q (57000*δ)) : ∀ i, Vein.Ready g (extra i) := by
  have q := Nacre.turn ev n m
  have k4 := Nacre.phases ev n v 5 10 11 1 false false 6 74
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a5t1 m.a10t1 (by norm_num) (by decide) (by decide)
  have k7 := Nacre.phases ev n v 3 14 15 2 false false 7 92
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a3t2 m.a14t2 (by norm_num) (by decide) (by decide)
  have k10 := Nacre.phases ev n v 19 4 20 2 false false 10 93
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a19t2 m.a4t2 (by norm_num) (by decide) (by decide)
  have k11 := Nacre.phases ev n v 21 5 22 1 true true 11 94
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a21t1 m.a5t1 (by norm_num) (by decide) (by decide)
  have k16 := Nacre.phases ev n v 3 30 29 1 false false 16 76
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a3t1 q (by norm_num) (by decide) (by decide)
  have k22 := Nacre.phases ev n v 37 5 38 1 false false 19 84
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a37t1 m.a5t1 (by norm_num) (by decide) (by decide)
  have k23 := Nacre.phases ev n v 16 40 39 0 false false 20 61
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a16t0 m.a40t0 (by norm_num) (by decide) (by decide)
  have k36 := Nacre.phases ev n v 49 10 30 2 false false 21 86
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a49t2 m.a10t2 (by norm_num) (by decide) (by decide)
  have k45 := Nacre.phases ev n v 37 18 55 1 true true 22 81
    rfl (by decide) (by decide) rfl rfl (by decide)
    m.a37t1 m.a18t1 (by norm_num) (by decide) (by decide)
  intro i
  fin_cases i
  · exact Nacre.triple (a:=10) (b:=5) (c:=11) ev n 6 false false
      (Foil.select false false k4.2) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=10) (b:=5) (c:=11) ev n 6 true true
      (Foil.select true true k4.2) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=3) (b:=14) (c:=15) ev n 7 true false
      (Foil.select true false k7.1) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=19) (b:=4) (c:=20) ev n 10 true false
      (Foil.select true false k10.1) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=21) (b:=5) (c:=22) ev n 11 false false
      (Foil.select false false k11.1) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=3) (b:=30) (c:=29) ev n 16 true true
      (Foil.select true true k16.1) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=37) (b:=5) (c:=38) ev n 19 true true
      (Foil.select true true k22.1) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=40) (b:=16) (c:=39) ev n 20 false false
      (Foil.select false false k23.2) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=40) (b:=16) (c:=39) ev n 20 true true
      (Foil.select true true k23.2) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=10) (b:=49) (c:=30) ev n 21 false false
      (Foil.select false false k36.2) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=10) (b:=49) (c:=30) ev n 21 true false
      (Foil.select true false k36.2) rfl (by decide) (by decide)
  · exact Nacre.triple (a:=37) (b:=18) (c:=55) ev n 22 false false
      (Foil.select false false k45.1) rfl (by decide) (by decide)
  · exact shared_pair g n m 0
  · exact shared_pair g n m 1

#print axioms finish
end
end MIPStar.Connes.Phase3Wing.Nacre
