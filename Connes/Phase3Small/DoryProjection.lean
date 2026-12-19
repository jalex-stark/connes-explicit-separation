import Connes.Phase3Small.DoryPair

namespace MIPStar.Connes.Phase3Small.Dory
open Square Matrix Weft Crew Oar
open Moor (lo hi)
open Braid.Frame (table)
open Win (sign side)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16384
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}
  (s : Attempt (page first) T ε) (safe : Safe s)

theorem same34 : Step ε T T (Tiller.gate34 s) (s.B 15) := by
  have k := (s.test 34 15 (by decide)).signs (fun a => sign a 1) (fun b => sign b 1)
    (fun i j u => u) (by decide)
  exact k.mono (by linarith)

include safe
theorem pair4 :
    Square.Close (241*ε) (T*(s.B 4).val - T*(s.B 15).val*(s.B 4).val)
      ((hi s*(s.B 25).val*(s.B 15).val-hi s*(s.B 25).val) -
       (lo s*(s.B 15).val*(s.B 25).val*(s.B 15).val-lo s*(s.B 15).val*(s.B 25).val)) := by
  have h := twice (branch s safe)
  rw [Matrix.mul_sub] at h
  simp only [← Matrix.mul_assoc] at h
  have g : Square.Close ε ((Tiller.gate34 s).val*T) (T*(s.B 15).val) := same34 s
  have f := sub (Square.Close.refl (T*(s.B 4).val)) (g.right (s.B 4)).symm
  have r := Square.Close.right (Tiller.down s) (s.B 25)
  have l := sub (Square.Close.refl (hi s*(s.B 25).val*(s.B 15).val-hi s*(s.B 25).val))
    (sub (r.right (s.B 15)) r)
  exact ((f.trans h).trans l).mono (by linarith)

theorem corner16 (i : I) :
    Square.Close (34*ε)
      (s.frame.atC i*(s.B 16).val - s.frame.atC i*(s.B 10).val*(s.B 16).val)
      (s.frame.atC i*(s.B 10).val*(s.B 2).val - s.frame.atC i*(s.B 2).val) := by
  have q := (pair16 s safe).lproj ((s.frame.p 0).Eproj i)
  simp only [Matrix.mul_sub, ← Matrix.mul_assoc] at q
  exact q

theorem low4 {i : I} (e : Tiller.Low i) :
    Square.Close (241*ε)
      (s.frame.atC i*(s.B 4).val - s.frame.atC i*(s.B 15).val*(s.B 4).val)
      (s.frame.atC i*(s.B 15).val*(s.B 25).val -
       s.frame.atC i*(s.B 15).val*(s.B 25).val*(s.B 15).val) := by
  have q := (pair4 s safe).lproj ((s.frame.p 0).Eproj i)
  simp only [Matrix.mul_sub,← Matrix.mul_assoc,(Tiller.fromLow s e).1,(Tiller.fromLow s e).2,
    Matrix.zero_mul,sub_zero, zero_sub,neg_sub] at q
  exact q

theorem high4 {i : I} (e : Tiller.High i) :
    Square.Close (241*ε)
      (s.frame.atC i*(s.B 4).val - s.frame.atC i*(s.B 15).val*(s.B 4).val)
      (s.frame.atC i*(s.B 25).val*(s.B 15).val - s.frame.atC i*(s.B 25).val) := by
  have q := (pair4 s safe).lproj ((s.frame.p 0).Eproj i)
  simp only [Matrix.mul_sub,← Matrix.mul_assoc,(Tiller.fromHigh s e).1,(Tiller.fromHigh s e).2,
    Matrix.zero_mul,sub_zero] at q
  exact q

#print axioms pair4
#print axioms low4
#print axioms high4
end
end MIPStar.Connes.Phase3Small.Dory
