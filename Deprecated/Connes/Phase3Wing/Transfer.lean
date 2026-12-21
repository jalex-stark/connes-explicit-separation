import Deprecated.Connes.Phase3Wing.Directions
import Deprecated.Connes.Phase3Wing.Fused

/-! Preserve the directional estimates when the remaining mirrors are
inserted. The two systems share their right-hand observables at every
location used by a direction. -/
namespace MIPStar.Connes.Phase3Wing
open Square Prism Matrix AltPort Trit Clip Cross BlockWing.Span
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k}
  {X : Fin 98 → Obs d}
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

structure Full (g : Registers T Q δ) : Prop where
  main : Angles g (2048*δ)
  turn : Slide T (2048*δ) (g.u (1,0)) (g.u (30,0)) true
  left : Slide T (2048*δ) (g.u (0,0)) (g.u (40,0)) true
  last : Slide T (2048*δ) (g.u (32,0)) (g.u (23,0)) true

theorem main_angles (g : Registers T Q (2^30*δ)) (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) :
    Angles g (2048*(2^30*δ)) := by
  have e := rung early_valid direct ev n
  obtain ⟨r,h⟩ := Layer.obtain_model early_valid e 0 (by decide)
  have t := directions r h
  have all : needed.all (fun z => decide ((early z.1).stage ≤ 1 ∧ (early z.2).stage ≤ 1)) =
      true := by decide
  intro z u
  have v := of_decide_eq_true (List.all_eq_true.mp all z u)
  have a : standin Q early 1 0 z.1 = Q z.1 := if_pos v.1
  have b : standin Q early 1 0 z.2 = Q z.2 := if_pos v.2
  exact (anti_first (z:=g) a b (t z u)).mono (by linarith only [n])

theorem full (g : Registers T Q (2^30*δ)) (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) :
    Full g := by
  have e := layer_zero good (straight n ev)
  obtain ⟨r,h⟩ := Layer.obtain_model good e 0 (by decide)
  have a := Clip.read_raw ev
  have v : BlockWing.Scope scheme find 0 r X :=
    ⟨BlockWing.standin_raw good e _,BlockWing.from_rect good a n⟩
  have x := stage0 r h v 49 76 23 0 0 rfl
  have y := second 0 r h v a 39 3 93 0 0 rfl
  have z := second 0 r h v a 60 68 80 0 0 rfl
  have first (i : Fin 61) (h : (find i).stage ≤ 0) : standin Q find 0 0 i = Q i := if_pos h
  refine ⟨main_angles g ev n,?_,?_,?_⟩
  · have j := anti_first (z:=g) (first 30 (by decide)) (first 1 (by decide)) x
    exact (Twine.switch j).mono (by norm_num [price,budget]; linarith only [n])
  · have j := anti_first (z:=g) (first 0 (by decide)) (first 40 (by decide)) y
    exact j.mono (by norm_num [price,budget]; linarith only [n])
  · have j := anti_first (z:=g) (first 23 (by decide)) (first 32 (by decide)) z
    exact (Twine.switch j).mono (by norm_num [price,budget]; linarith only [n])

#print axioms main_angles
#print axioms full
end
end MIPStar.Connes.Phase3Wing
