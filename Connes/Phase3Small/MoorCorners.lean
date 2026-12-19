import Connes.Phase3Small.OarAPaths
import Connes.Phase3Small.TwigOffer

/-! Row 33 carries one complete control and a second sign only on
the active branch. The D8 mirror transports between the two sides. -/
namespace MIPStar.Connes.Phase3Small.Moor
open Square Matrix Weft
open OarA
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (Crew.page Oar.first) T ε)

abbrev A := (s.P 33).row 0
abbrev F := (s.P 33).row 2
abbrev W := (s.P 9).row 2
abbrev P := part (s.P 33) 0 true
abbrev hi := s.frame.atC 1 + s.frame.atC 3
abbrev lo := s.frame.atC 0 + s.frame.atC 2
abbrev H := (s.frame.p 0).pick (together 1 3)

theorem HH : H s * hi s = hi s := by
  have h : IsStarProjection (H s) := (s.frame.p 0).pick_proj _
  have z : hi s = H s*T := by rw [H,Obs.split_pair _ (by decide),Matrix.add_mul]; rfl
  rw [z,← Matrix.mul_assoc,h.isIdempotentElem.eq]

theorem HL : H s * lo s = 0 := by
  have h := Energy.miss (s.frame.p 0) (together 1 3) (together 0 2) (by decide)
  have z : lo s = (s.frame.p 0).pick (together 0 2)*T := by
    rw [Obs.split_pair _ (by decide),Matrix.add_mul]; rfl
  rw [H,z,← Matrix.mul_assoc,h,Matrix.zero_mul]

theorem a01 : Step (23*ε) (s.frame.atC 0) (s.frame.atC 1) (A s) (s.B 8) := by
  have h := c8_01 s 33 false e33_01
  rw [Attempt.edge,e33_01.sum,Obs.shift_move,twist,if_neg (by decide),Nat.cast_ofNat] at h
  exact h

theorem a23 : Step (46*ε) (s.frame.atC 2) (s.frame.atC 3) (A s) (s.B 8) := by
  have h := c8_23 s 33 false e33_23
  rw [Attempt.edge,e33_23.sum,Obs.shift_move,twist,if_neg (by decide),Nat.cast_ofNat] at h
  exact h

theorem n02 : Step (23*ε) (s.frame.atC 0) (s.frame.atC 2) (W s) (s.B 26) := by
  have h := c26_02 s 9 false e9_02
  rw [Attempt.edge,e9_02.sum,Obs.shift_move,twist,if_neg (by decide),Nat.cast_ofNat] at h
  exact h

theorem lo_move : Square.Close (69*ε) ((A s).val*lo s) (hi s*(s.B 8).val) := by
  rw [lo,hi,Matrix.mul_add,Matrix.add_mul]
  exact ((Square.Close.add (a01 s) (a23 s))).mono (by linarith)

theorem hi_move : Square.Close (69*ε) ((A s).val*hi s) (lo s*(s.B 8).val) := by
  have r := Step.inv (show Step (69*ε) (lo s) (hi s) (A s) (s.B 8) from lo_move s)
  rw [s.B_inv,show (A s)⁻¹ = A s from Obs.spin_inv _ _] at r
  exact r

abbrev path := A s * W s * A s
abbrev mirror := s.B 8 * s.B 26 * s.B 8

theorem out : Step (92*ε) (s.frame.atC 1) (s.frame.atC 3) (path s) (mirror s) := by
  have h := (a01 s).inv
  rw [s.B_inv,show (A s)⁻¹ = A s from Obs.spin_inv _ _] at h
  exact (((a23 s).comp (n02 s)).comp h).mono (by linarith)

theorem back : Step (92*ε) (s.frame.atC 3) (s.frame.atC 1) (path s) (mirror s) := by
  have t := (out s).inv
  simp only [path,mirror,_root_.mul_inv_rev,s.B_inv,show (A s)⁻¹ = A s from Obs.spin_inv _ _,
    show (W s)⁻¹ = W s from Obs.spin_inv _ _,mul_assoc] at t ⊢
  exact t

#print axioms hi_move
#print axioms lo_move
#print axioms out
#print axioms back
end
end MIPStar.Connes.Phase3Small.Moor
