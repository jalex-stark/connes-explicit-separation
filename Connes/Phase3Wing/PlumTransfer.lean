import Connes.Phase3Wing.PlumPrimer
import Connes.Phase3Wing.VeinEvidence
import Connes.Phase3Wing.PlumControl

/-! At gate 22 keep the positive activation of sign 37. At gate 45
keep the negative activation of the same sign. Their common selector
can be recovered without its own side question. -/
namespace MIPStar.Connes.Phase3Wing.Plum
open Nacre
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 60 k} {X : Fin 98 → Obs d}

theorem transfer {z : Fin 60} (g : Registers T (standin Q find 0 z) δ)
    (h : Vein.Evidence g (cut scheme find 0)) (r : Raw T Q X scheme (12/5*δ))
    (law : Row g (0,0) (1,0) (2,0))
    (x5 : Slide T (35936*δ) (g.u (1,0)) (g.u (5,0)) true)
    (x18 : Slide T (260000*δ) (g.u (1,0)) (g.u (18,0)) true)
    (x51 : Slide T (1000000*δ) (g.u (2,0)) (g.u (51,0)) true) :
    Slide T (1250000*δ) (g.u (1,0)) (g.u (37,0)) true ∧
    Near T (Clip.read Q (0,0)) (Clip.read Q (37,0)) (30000*(12/5*δ)) := by
  have cap := Foil.cap_of_test
    (h.tested (37,0) (5,0) (38,0) 88 rfl (by decide) (by decide))
    (h.paired (37,0) (5,0) 88 rfl)
    (h.paired (37,0) (38,0) 88 rfl)
    (h.paired (1,0) (38,0) 22 rfl) x5
  let Z := yes (Q 55)
  have hz : IsStarProjection Z := yes_proj _
  have ea := (r 89).tests (55,0) (by decide)
  have ed := (r 19).tests (55,0) (by decide)
  have eb := (r 89).tests (18,1) (by decide)
  have et := (r 19).tests (51,0) (by decide)
  have ok (i : Fin 60) (t : (find i).stage ≤ 0) : standin Q find 0 z i = Q i := if_pos t
  have a := control (A:=X 89) (B:=X 19) g law cap x18 x51
    (h.paired (18,1) (37,0) 89 rfl) (h.paired (51,0) (1,0) 19 rfl)
    (h.paired (18,0) (2,0) 33 rfl) (h.paired (18,0) (37,0) 89 rfl) hz
  simp only [Clip.read,ok 0 (by decide),ok 1 (by decide),ok 18 (by decide),
    ok 37 (by decide),ok 51 (by decide)] at a ⊢
  exact a ea ed eb et

#print axioms transfer
end
end MIPStar.Connes.Phase3Wing.Plum
