import Connes.Phase3Wing.NacreStage1
import Connes.Phase3Wing.NacreBridge

/-! At gate 22 keep the positive activation of sign 37. At gate 45
keep the negative activation of the same sign. Their common selector
can be recovered without its own side question. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 60 k} {X : Fin 97 → Obs d}

theorem transfer (g : Registers T (standin Q find 0 0) δ)
    (h : Vein.Evidence g (cut scheme find 0)) (r : Raw T Q X scheme (12/5*δ))
    (law : Row g (0,0) (1,0) (2,0))
    (x5 : Slide T (35936*δ) (g.u (1,0)) (g.u (5,0)) true)
    (x18 : Slide T (260000*δ) (g.u (1,0)) (g.u (18,0)) true)
    (x51 : Slide T (1000000*δ) (g.u (2,0)) (g.u (51,0)) true) :
    Slide T (1250000*δ) (g.u (1,0)) (g.u (37,0)) true ∧
    Near T (Clip.read Q (0,0)) (Clip.read Q (37,0)) (30000*(12/5*δ)) := by
  have cap := Foil.cap_of_test
    (h.tested (37,0) (5,0) (38,0) 19 rfl (by decide) (by decide))
    (h.paired (37,0) (5,0) 19 rfl)
    (h.paired (37,0) (38,0) 19 rfl)
    (h.paired (1,0) (38,0) 84 rfl) x5
  let Z := yes (Q 55)
  have hz : IsStarProjection Z := yes_proj _
  have ea := (r 22).tests (55,0) (by decide)
  have ed := (r 81).tests (55,0) (by decide)
  have eb := Lace.observed (g:=g) (p:=(37,1)) (q:=(18,1)) hz ea
    ((r 22).tests (18,1) (by decide))
  have et := Lace.observed (g:=g) (p:=(1,1)) (q:=(51,0)) hz ed
    ((r 81).tests (51,0) (by decide))
  have y := eb
  have o := et
  rw [show g.u (37,1) = -(g.u (37,0)) from g.flipped (37,0),L_neg,← sub_eq_add_neg] at y
  rw [show g.u (1,1) = -(g.u (1,0)) from g.flipped (1,0),L_neg,← sub_eq_add_neg] at o
  have x37 := branch (g.involution (1,0)) (g.involution (37,0)) cap
    (g.mirrored _) (g.mirrored (18,1)) (g.mirrored _)
    (h.paired (18,1) (37,0) 22 rfl) (h.paired (51,0) (1,0) 81 rfl)
    (Twine.switch (anti_flip 0 1 x18)) y o g.nonneg
  refine ⟨x37,?_⟩
  have ra := (right_anti (1,1) (37,1) x37).mono
    (show 480*δ+1250000*δ/2 ≤ 626000*δ by linarith only [g.nonneg])
  have coupled' := coupled (Clip.proj _ (1,1)) (Clip.proj _ (37,1)) hz ed ea ra g.nonneg
  have followed := follow (g.mirrored (1,1)) (g.mirrored (37,1)) (anti_flip 1 1 x37)
    (anti_flip 1 1 x18) coupled' eb et g.nonneg
  rw [show g.u (37,1) = -(g.u (37,0)) from g.flipped (37,0),
      show g.u (18,1) = -(g.u (18,0)) from g.flipped (18,0),neg_prod,prod_neg,neg_neg] at followed
  have sa : Slide T (16384*δ) (g.u (2,0)) (g.u (1,1)) false := by
    let j := Row.law ![0,1,2] law
    have kt : AtVec T (8192*δ+8192*δ) (g.u (2,0)*g.u (1,0)) (g.u (1,0)*g.u (2,0)) :=
      (j 2 1 0 (by decide)).trans (j 1 2 0 (by decide)).symm
    rw [show g.u (1,1) = -(g.u (1,0)) from g.flipped (1,0),Slide,twist,if_neg (by decide),prod_neg,neg_prod]
    exact kt.neg.mono (by linarith only)
  have w := exchange (g.mirrored (1,1)) (g.mirrored (2,0)) (g.mirrored (18,0))
    (g.mirrored (37,0)) sa x51
    (Twine.switch (anti_flip 1 0 x18)) (h.paired (18,0) (2,0) 88 rfl)
    (h.paired (18,0) (37,0) 22 rfl) followed g.nonneg
  have b := bridge (g.mirrored (2,0)) (g.mirrored (37,0))
    (Row.law ![0,1,2] law 1 2 0 (by decide)) x37 w g.nonneg
  have observed := mirror_pair (i:=(0,0)) (j:=(37,0)) (g:=g) b
  have ok (i : Fin 60) (t : (find i).stage ≤ 0) : standin Q find 0 0 i = Q i := if_pos t
  simpa only [Clip.read,ok 0 (by decide),ok 37 (by decide)] using observed

#print axioms transfer
end
end MIPStar.Connes.Phase3Wing.Nacre
