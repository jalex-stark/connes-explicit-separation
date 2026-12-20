import Connes.Phase3Obstruction.SundialGain

/-! An explicit list of heat lengths. Last cycle first for composition
and induction, following CrownIterate for the CP structure. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Weighted Heat
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d : ℕ} (B : Six d)

noncomputable def tape : List ℕ → (CMatrix d →CP CMatrix d)
  | [] => Crown.chain (B.channel 0) 0
  | k::ks => applyAfter (B.channel (ticks k)) (tape ks)

theorem last (k : ℕ) (ks : List ℕ) (X : CMatrix d) :
    tape B (k::ks) X = B.channel (ticks k) (tape B ks X) := rfl

variable [NeZero d]

theorem unitTape (ks : List ℕ) : tape B ks 1 = 1 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [last,ih,B.channel_one]

theorem traceTape (ks : List ℕ) (X : CMatrix d) :
    normalizedTrace (tape B ks X) = normalizedTrace X := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [last,B.channel_trace,ih]

def days : List ℕ := [9,9,9,10,11,13,18,29,46]

theorem count : days.length = 9 := rfl
theorem budget : (days.map ticks).sum = 17248 := rfl

#print axioms unitTape
#print axioms traceTape
end MIPStar.Connes.Phase3Obstruction.Sundial
