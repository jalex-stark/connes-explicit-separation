import Connes.GapFormal.Games
import Connes.Dinur.SecantPacking
import Mathlib.Data.Nat.Log

/-! Dinur/paper/costscaleprice.tex sec:scaleprice. Only the four transmitted
messages count. Use one least fixed-length binary index per alphabet. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur

/-- Sum of the four independently rounded binary code lengths for one play (sec:scaleprice). -/
def messageBits (C : CGame) : ℕ :=
  Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB

/-- Round each of the four messages separately to a whole number of bytes (sec:scaleprice). -/
def messageBytes (C : CGame) : ℕ :=
  (Nat.clog 2 C.nX + 7)/8 + (Nat.clog 2 C.nY + 7)/8 +
  (Nat.clog 2 C.nA + 7)/8 + (Nat.clog 2 C.nB + 7)/8

/-- The caps are fixed before the questions are drawn. The extra flag is already included in each
question budget (sec:scaleprice). -/
theorem message_caps (C : CGame) {x y a b : ℕ} (hx : C.nX ≤ 2^x) (hy : C.nY ≤ 2^y)
    (ha : C.nA ≤ 2^a) (hb : C.nB ≤ 2^b) :
    messageBits C ≤ x+y+a+b ∧
    messageBytes C ≤ (x+7)/8+(y+7)/8+(a+7)/8+(b+7)/8 := by
  have h : 1 < (2:ℕ) := by decide
  rw [← Nat.clog_le_iff_le_pow h] at hx hy ha hb
  unfold messageBits messageBytes
  omega

/-- Scale Price's four advertised widths imply the stated total and byte count (sec:scaleprice). -/
theorem scale_caps (C : CGame) (hx : C.nX ≤ 2^2060303) (hy : C.nY ≤ 2^2060303)
    (ha : C.nA ≤ 2^1268503) (hb : C.nB ≤ 2^1268503) :
    messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  message_caps C hx hy ha hb

#print axioms message_caps
#print axioms scale_caps
end MIPStar.GapFormal
