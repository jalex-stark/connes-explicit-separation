import Connes.Phase3Small.TillerDiag
import Deprecated.Connes.Phase3Small.TillerMirror

/-! Declarations formerly in `Connes.Phase3Small.TillerDiag` that no main theorem uses. -/

/-! Two-step transports give short proofs of the missing directions.
These estimates live on the undilated state. -/
namespace MIPStar.Connes.Phase3Small.Tiller
open Square Matrix Crew Oar Phase3Gap
open Moor (lo hi)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 16384
variable {d k : ℕ} {T : Rect d k} {ε a b c : ℝ}
  {s : Attempt (page first) T ε} {y : Fin 31} {i j l : I} {n : ℕ}
  {P Q : U d} {V W : U k}

theorem connect (e : i ≠ j)
    (r : Square.Close a (s.frame.atC i*(s.B y).val) (s.frame.atC i*V.val*W.val))
    (p : Step b (s.frame.atC l) (s.frame.atC i) P V)
    (q : Step c (s.frame.atC j) (s.frame.atC l) Q W)
    (t : a+(b+c)+ε ≤ (n:ℝ)/2*ε) :
    Lane.Dir s n y i j := by
  have f := p.comp q
  rw [Step,R_mul] at f
  have k := (r.trans f.symm).rproj (s.frame.Wproj i j)
  have z := (s.frame.W_drop e).left (P*Q)
  rw [L,Matrix.mul_assoc _ (s.frame.atC j)] at k
  rw [Matrix.mul_zero] at z
  have h := (k.trans z.symm).mono t
  rw [Square.Close,sub_zero] at h
  exact h

variable (s) (safe : Safe s)

theorem corner16 (safe : Safe s) (i : I) :
    Square.Close (12754*ε) (s.frame.atC i*(s.B 16).val)
      (s.frame.atC i*(s.B 10).val*(s.B 2).val) := by
  have u := (mirror16 s safe).lproj ((s.frame.p 0).Eproj i)
  simp only [← Matrix.mul_assoc] at u
  exact u

include safe

theorem low4 {i : I} (e : Low i) :
    Square.Close (19320*ε) (s.frame.atC i*(s.B 4).val)
      (s.frame.atC i*(s.B 15).val*(s.B 25).val) := by
  have u := (mirror4 s safe).lproj ((s.frame.p 0).Eproj i)
  rw [Matrix.mul_add] at u
  simp only [← Matrix.mul_assoc,(fromLow s e).1,(fromLow s e).2,Matrix.zero_mul,add_zero] at u
  exact u

theorem high4 {i : I} (e : High i) :
    Square.Close (19320*ε) (s.frame.atC i*(s.B 4).val)
      (s.frame.atC i*(s.B 25).val*(s.B 15).val) := by
  have u := (mirror4 s safe).lproj ((s.frame.p 0).Eproj i)
  rw [Matrix.mul_add] at u
  simp only [← Matrix.mul_assoc,(fromHigh s e).1,(fromHigh s e).2,Matrix.zero_mul,zero_add] at u
  exact u

#print axioms connect
#print axioms low4
end
end MIPStar.Connes.Phase3Small.Tiller
