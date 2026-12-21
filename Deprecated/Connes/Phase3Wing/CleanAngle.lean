import Connes.Phase3Wing.CleanAngle
import Deprecated.Connes.Phase3Wing.Guide

/-! Declarations formerly in `Connes.Phase3Wing.CleanAngle` that no main theorem uses. -/

/-! Retain the smaller charge of each individual comparison in the two opposite branches. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
  {p q r s0 : U d} {V : U k} {τ : ℝ}

theorem complete_raw {W : U k} (m : Step (80*δ) T T s0 V) (x : Step (80*δ) T T p W)
    (h : Square.Close (2048*δ) (L q (T+L p T)) (L r (T+L p T)))
    (hp : Slide T η s0 p true) (hq : Slide T η s0 q true) (hr : Slide T η s0 r false)
    : AtVec T (3*η+2368*δ) (q*p) r := by
  have l := Slide.append hq hp x
  have v := Slide.append hr hp x
  rw [show (true ^^ true) = false by decide] at l
  rw [show (false ^^ true) = true by decide] at v
  have y := Refine.dual_add m hq l
  have z := Refine.dual_sub m hr v
  have t := (((y.symm.trans (h.L s0)).trans z).R V⁻¹).neg
  rw [← R_mul,← R_mul,mul_inv_cancel,R_one,R_one,neg_neg] at t
  rw [add_L,add_L] at h
  rw [sub_L,sub_L] at t
  have w := Cross.reverse h t
  rw [show ∀ X Y : Rect d k, (X+Y)-(X-Y) = Y+Y by intros; abel,
      show ∀ X Y : Rect d k, (X+Y)-(-(X-Y)) = X+X by intros; abel] at w
  rw [AtVec,L_mul]
  exact doubled w (by linarith only)

section
variable {p q r y : Pin w} {a b c : Fin w}

def Settled (g : Registers T Q δ) (p q r : Pin w) :=
  AtVec T (10560*δ) (g.u p * g.u q) (g.u r)

theorem settle (h : g.Branch p q r)
    (hp : Slide T (2048*δ) (g.u y) (g.u p) true)
    (hq : Slide T (2048*δ) (g.u y) (g.u q) true)
    (hr : Slide T (2048*δ) (g.u y) (g.u r) false)
    (t : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    Settled g p q r ∧ Settled g q p r := by
  have a := g.nonneg
  have w := Refine.complete_raw (g.mirrored y) (g.mirrored p) h hp hq hr
  exact ⟨(t.trans w).mono (by linarith),w.mono (by linarith)⟩

theorem unsign (x y : Bool)
    (h : Settled g (a,Trit.bit x) (b,Trit.bit y) (c,Trit.bit (x ^^ y))) :
    Settled g (a,0) (b,0) (c,0) := by
  rw [Settled,bit_u,bit_u,bit_u,← twist_mul,← mul_twist,twist_xor] at h
  have t := h.signed (x ^^ y)
  rw [twist_xor,twist_xor,Bool.xor_self] at t
  exact t
end

#print axioms complete_raw
#print axioms settle
end
end MIPStar.Connes.Phase3Wing.Refine
