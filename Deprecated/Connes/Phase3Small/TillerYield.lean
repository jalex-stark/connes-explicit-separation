import Deprecated.Connes.Phase3Small.TillerMeasure
import Deprecated.Connes.Phase3Small.MoorFirst
import Deprecated.Connes.Phase3Small.SailAnti
import Deprecated.Connes.Phase3Small.Oar

/-! Recover restricted signs of a hidden pair before dilation. -/
namespace MIPStar.Connes.Phase3Small.Tiller
open Square Matrix Weft Crew Oar
open Braid.Frame (table)
open Win (sign side)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
variable {d k : ℕ} {T X Y : Rect d k} {ε h : ℝ} {g c : J} {P : Obs d} {C : U d}

theorem send {V : U k} (m : Step h X Y (P.row g) V) (c : J) (C : U d) (a : I) :
    Square.Close h ((reread g c P C a*Y)*V.val) (pm (sign a g) • (reread g c P C a*X)) := by
  have r := left (Square.Close.symm m) g c P C a
  rw [L,R,← Matrix.mul_assoc,← Matrix.mul_assoc,gate,Matrix.smul_mul] at r
  exact r

theorem splice {R : M d} {V W : U k} {j l m : J} {h' : ℝ} {a : I} {Z : Rect d k}
    (u : Square.Close h ((R*X)*V.val) (pm (sign a j) • (R*Y)))
    (v : Square.Close h' ((R*Y)*W.val) (pm (sign a l) • (R*Z)))
    (e : (sign a j ^^ sign a l) = sign a m) :
    Square.Close (h+h') (R*((X*V.val)*W.val)) (pm (sign a m) • (R*Z)) := by
  have w := u.right W
  rw [Matrix.smul_mul] at w
  have r := w.trans (v.pm (sign a j))
  rw [smul_smul,← pm_xor,e,Matrix.mul_assoc R X,Matrix.mul_assoc R] at r
  exact r

variable (s : Attempt (page first) T ε) (safe : Safe s)

abbrev K (s : Attempt (page first) T ε) (x : Fin 51) (c : J) :=
  reread (axis first x) c (s.P x) (control s c)

include safe in
theorem read {x : Fin 51} {c : J} (w : Works s x c 797) {y : Fin 31} (t : y ∈ table.choices x)
    {j : J} (bad : ∀ a b, sign a j ≠ sign b 1 → table.check x y a b = false) (a : I) :
    Square.Close (3188*ε) ((K s x c a*T)*(s.B y).val) (pm (sign a j) • (K s x c a*T)) := by
  have z := full (T:=T) (R:=K s x c a) (s.Q y) (sign a j)
    (show 0 ≤ (797:ℝ)*ε by linarith only [s.pos]) (fun b h =>
      fixed s x c 797 Oar.frame safe w (by decide) y t a b (bad a b h))
  exact z.mono (by linarith)

include safe in
theorem masked {x : Fin 51} {c : J} (w : Works s x c 797) {y : Fin 31} (t : y ∈ table.choices x)
    {j : J} {v : Bits} (m : Square.Close ε X (T*(s.Q y).pick v))
    (bad : ∀ a b, v b = true → sign a j ≠ sign b 1 → table.check x y a b = false) (a : I) :
    Square.Close (3190*ε) ((K s x c a*X)*(s.B y).val) (pm (sign a j) • (K s x c a*X)) := by
  have z := signal (T:=T) (R:=K s x c a) (s.Q y) v (sign a j)
    (show 0 ≤ (797:ℝ)*ε by linarith only [s.pos]) (fun b r h =>
      fixed s x c 797 Oar.frame safe w (by decide) y t a b (bad a b r h))
  have e := left m (axis first x) c (s.P x) (control s c) a
  exact (((e.right (s.B y)).trans z).trans (e.symm.pm (sign a j))).mono (by linarith)

end
end MIPStar.Connes.Phase3Small.Tiller
