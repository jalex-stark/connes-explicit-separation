import Connes.HalfGap.Main

/-!
The half-gap game with four messages of at most 566,382 bytes in total.
The statement is repeated with the message lengths written out, then the axioms are printed.
-/
set_option pp.fullNames true

open MIPStar

example : ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
    C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
    Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB ≤ 4531056 ∧
    (Nat.clog 2 C.nX + 7) / 8 + (Nat.clog 2 C.nY + 7) / 8 +
      (Nat.clog 2 C.nA + 7) / 8 + (Nat.clog 2 C.nB + 7) / 8 ≤ 566382 :=
  GapFormal.HalfGap.half_gap_bytes

#check @MIPStar.GapFormal.HalfGap.half_gap_bytes
#print MIPStar.GapFormal.messageBits
#print MIPStar.GapFormal.messageBytes
#print axioms MIPStar.GapFormal.HalfGap.half_gap_bytes
