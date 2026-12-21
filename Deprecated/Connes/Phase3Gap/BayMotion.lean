import Deprecated.Connes.Phase3Gap.BayMotionBase
import Deprecated.Connes.Phase3Small.Fletch
import Deprecated.Connes.Phase3Gap.PointForce
import Deprecated.Connes.Phase3Gap.Bridge
import Deprecated.Connes.Phase3Gap.Payload

/-! Declarations formerly in `Connes.Phase3Gap.BayMotion` that no main theorem uses. -/

/-! The two columns hold the first sign on complementary parts of the
zeroth row. The product of their restricted reflections is unitary even
when the columns themselves do not commute. -/
namespace MIPStar.Connes.Phase3Gap.Bay
open Square Matrix AltPort Finset Weft
open Win (sign)
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {P : Obs d} {Q : Obs k} {ε : ℝ}
  {c : Play n m} {s : Code n m} {x w : Fin n} {y : Fin m} {f : J}
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def neg (Q : Obs k) (p : Bool) := Q.spin fun i => (sign i 0 == p) && sign i 1

theorem commute (b : Bits) (u : Bits) :
    (Q.spin b).val * Q.pick u = Q.pick u * (Q.spin b).val := by
  simp only [Obs.spin,Obs.pick,Obs.eval_mul]
  congr 1
  funext i
  exact mul_comm _ _

theorem empty (Q : Obs k) (p : Bool) :
    part Q 0 (!p) * (neg Q p).val = part Q 0 (!p) := by
  simp only [part,neg,Obs.spin,Obs.pick,Obs.eval_mul]
  congr 1
  funext i
  cases p <;> cases sign i 0 <;> simp [bit,pm]

theorem active (u : Weft.Trial (play c s) T ε) {p : Bool} (h : side c s x w y f p) :
    Step (ε/2) (part (u.P w) 2 p*T) (part (u.P w) 2 p*T)
      (Clip.reflect (part_proj (u.P x) f true)) (neg (u.Q y) p) := by
  obtain ⟨a,b,z,r⟩ := h
  have e : Square.Close (ε/8) (part (u.P w) 2 p*T) (T*part (u.Q y) 0 p) :=
    (test u w y b 2).all _ _ (fun _ _ k => congrArg (· == p) k)
      (fun i j k => congrArg (· == p) (z i j k))
  have t := (test u x y a f).spin (fun i => sign i f)
    (fun i => (sign i 0 == p) && sign i 1) (fun i => sign i 0 == p)
    (fun _ _ k => k) (by
      intro i j q h
      simpa only [h,Bool.true_and] using r i j q (beq_iff_eq.mp h))
  let V := (u.P x).spin fun i => sign i f
  let W := neg (u.Q y) p
  change Square.Close _ (V.val*T*part (u.Q y) 0 p) (T*W.val*part (u.Q y) 0 p) at t
  rw [Matrix.mul_assoc,Matrix.mul_assoc T,show W.val*part (u.Q y) 0 p =
    part (u.Q y) 0 p*W.val from commute _ _,← Matrix.mul_assoc T] at t
  rw [← reflect]
  exact (((e.left V).trans t).trans (e.symm.right W)).mono (by linarith)

theorem inactive (u : Weft.Trial (play c s) T ε) {p : Bool} (h : side c s x w y f p) :
    Step (ε/4) (part (u.P w) 2 (!p)*T) (part (u.P w) 2 (!p)*T)
      1 (neg (u.Q y) p) := by
  obtain ⟨_,b,z,_⟩ := h
  have e : Square.Close (ε/8) (part (u.P w) 2 (!p)*T) (T*part (u.Q y) 0 (!p)) :=
    (test u w y b 2).all _ _ (fun _ _ k => congrArg (· == !p) k)
      (fun i j k => congrArg (· == !p) (z i j k))
  have t := e.symm.right (neg (u.Q y) p)
  rw [Matrix.mul_assoc,empty] at t
  rw [Step,L_one]
  exact (e.trans t).mono (by linarith)

set_option maxHeartbeats 480000 in
theorem combined (u : Weft.Trial (play c s) T ε) {v : Fin m}
    (a : side c s x w y f true) (b : side c s x w v f false) :
    Step (3*ε/2) T T (Clip.reflect (part_proj (u.P x) f true))
      (neg (u.Q y) true * neg (u.Q v) false) := by
  have aa := inactive u a
  have bb := inactive u b
  rw [Bool.not_true] at aa
  rw [Bool.not_false] at bb
  have g := (active u a).comp bb
  have r := aa.comp (active u b)
  rw [mul_one] at g
  rw [one_mul] at r
  unfold Step at g r
  have h := Square.Close.add g r
  have e := part_sum (u.P w) 2
  rw [Fintype.sum_bool] at e
  unfold L R at h
  have st : part (u.P w) 2 true*T + part (u.P w) 2 false*T = T := by
    rw [← Matrix.add_mul,e,Matrix.one_mul]
  rw [← Matrix.mul_add,st,← Matrix.add_mul,st] at h
  exact h.mono (by linarith)

end
end MIPStar.Connes.Phase3Gap.Bay
