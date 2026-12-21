import Connes.Phase3Small.TillerMirror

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

variable (s) (safe : Safe s)

theorem self (i : I) : (s.frame.p 0).E i * s.frame.atC i = s.frame.atC i := by
  rw [Sharp.atC,← Matrix.mul_assoc,((s.frame.p 0).Eproj i).isIdempotentElem.eq]

theorem miss {i j : I} (h : i ≠ j) : (s.frame.p 0).E i * s.frame.atC j = 0 := by
  rw [Sharp.atC,← Matrix.mul_assoc, Obs.Eorth _ h,Matrix.zero_mul]

def Low (i : I) := i = 0 ∨ i = 2
def High (i : I) := i = 1 ∨ i = 3

theorem fromLow {i : I} (e : Low i) :
    (s.frame.p 0).E i * lo s = s.frame.atC i ∧ (s.frame.p 0).E i * hi s = 0 := by
  rw [lo,hi,Matrix.mul_add,Matrix.mul_add]
  rcases e with rfl|rfl
  · rw [self,miss s (by decide),miss s (by decide),miss s (by decide),add_zero,zero_add]
    exact ⟨rfl,rfl⟩
  · rw [self,miss s (by decide),miss s (by decide),miss s (by decide),zero_add,zero_add]
    exact ⟨rfl,rfl⟩

theorem fromHigh {i : I} (e : High i) :
    (s.frame.p 0).E i * hi s = s.frame.atC i ∧ (s.frame.p 0).E i * lo s = 0 := by
  rw [hi,lo,Matrix.mul_add,Matrix.mul_add]
  rcases e with rfl|rfl
  · rw [self,miss s (by decide),miss s (by decide),miss s (by decide),add_zero,zero_add]
    exact ⟨rfl,rfl⟩
  · rw [self,miss s (by decide),miss s (by decide),miss s (by decide),zero_add,zero_add]
    exact ⟨rfl,rfl⟩

include safe

theorem high25 {i : I} (e : High i) :
    Square.Close (316*ε) (s.frame.atC i*(s.B 25).val) (s.frame.atC i*(Moor.mirror s).val) := by
  have u := (Moor.recover s safe).lproj ((s.frame.p 0).Eproj i)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(fromHigh s e).1] at u
  exact u

theorem reach13 : Step (408*ε) (s.frame.atC 1) (s.frame.atC 3) (Moor.path s) (s.B 25) :=
  (Square.Close.trans (Moor.out s) (high25 s safe (i:=3) (.inr rfl)).symm).mono (by linarith)

theorem reach31 : Step (408*ε) (s.frame.atC 3) (s.frame.atC 1) (Moor.path s) (s.B 25) :=
  (Square.Close.trans (Moor.back s) (high25 s safe (i:=1) (.inl rfl)).symm).mono (by linarith)

#print axioms reach31
end
end MIPStar.Connes.Phase3Small.Tiller
