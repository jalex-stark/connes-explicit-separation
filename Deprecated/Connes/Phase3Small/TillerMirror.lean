import Connes.Phase3Small.TillerMirror
import Deprecated.Connes.Phase3Small.TillerYield

/-! Declarations formerly in `Connes.Phase3Small.TillerMirror` that no main theorem uses. -/

/-! Two formerly hidden Bob signals can be described in the original
strategy by transports along other, already controlled paths. -/
namespace MIPStar.Connes.Phase3Small.Tiller
open Square Matrix Weft Crew Oar
open Moor (lo hi)
open Braid.Frame (table)
open Win (sign side)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}
  (s : Attempt (page first) T ε) (safe : Safe s)

include safe in
theorem mirror16 : Square.Close (12754*ε)
    (T*(s.B 16).val) (T*(s.B 10).val*(s.B 2).val) := by
  rw [show 12754*ε = 2*(6377*ε) by ring]
  apply combine (P:=s.P 7) (g:=0) (c:=1) (C:=control s 1) (by decide)
    (by linarith only [s.pos])
  intro a
  have u := read s safe (OarA.row7 s) (y:=16) (j:=1) (by decide) (by decide) a
  have v := read s safe (OarA.row7 s) (y:=2) (j:=2) (by decide) (by decide) a
  have r := send (same7 s) 1 (control s 1) a
  have w := splice (m:=1) (V:=s.B 10) (W:=s.B 2) r v
    ((show ∀ a, (sign a 0 ^^ sign a 2) = sign a 1 by decide) a)
  rw [← Matrix.mul_assoc _ T (s.B 16).val]
  exact (u.trans w.symm).mono (by linarith)

include safe in
theorem mirror4 : Square.Close (19320*ε)
    (T*(s.B 4).val) (lo s*(s.B 15).val*(s.B 25).val + hi s*(s.B 25).val*(s.B 15).val) := by
  rw [show 19320*ε = 2*(9660*ε) by ring]
  apply combine (P:=s.P 34) (g:=1) (c:=0) (C:=control s 0) (by decide)
    (by linarith only [s.pos])
  intro a
  have u := read s safe (Moor.row34 s safe) (y:=4) (j:=0) (by decide) (by decide) a
  have z := s.side_test 25 (p:=side ((page first).col 25) 2) (i:=1) (j:=3) (by decide)
  rw [Obs.split_pair _ (by decide),Matrix.add_mul] at z
  have v := masked s safe (X:=hi s) (Moor.row34 s safe) (y:=25) (j:=2)
    (by decide) z (by decide) a
  have g := send (down s) 0 (control s 0) a
  have g' := send (up s) 0 (control s 0) a
  have f := splice (R:=K s 34 0 a) (m:=0) (V:=s.B 15) (W:=s.B 25) g v
    ((show ∀ a, (sign a 1 ^^ sign a 2) = sign a 0 by decide) a)
  have f' := splice (R:=K s 34 0 a) (m:=0) (V:=s.B 25) (W:=s.B 15) v g'
    ((show ∀ a, (sign a 2 ^^ sign a 1) = sign a 0 by decide) a)
  have k := f.add f'
  have whole : hi s + lo s = T := by
    rw [add_comm]
    exact all_corners s (by decide : Faces 0 2 1 3)
  rw [← smul_add,← Matrix.mul_add _ (hi s) (lo s),whole] at k
  rw [← Matrix.mul_assoc _ T (s.B 4).val,Matrix.mul_add]
  exact (u.trans k.symm).mono (by linarith)

#print axioms mirror16
#print axioms mirror4
end
end MIPStar.Connes.Phase3Small.Tiller
