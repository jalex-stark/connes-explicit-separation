import Connes.HalfGap.Base
import Connes.HalfGap.Game.Firth
import Connes.HalfGap.Game.Gate
import Connes.HalfGap.Game.GrovePlayer
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Mathlib.FieldTheory.Finite.GaloisField

/-! The complete half-gap game with four messages of at most 566,382 bytes in total. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Grove
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- A game of commuting value one and finite-dimensional value below 0.499999 whose
two questions and two answers take at most 4,531,056 bits, or 566,382 bytes. -/
theorem half_gap_bytes :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382 := by
  letI : Fintype (GaloisField 2 18) := Fintype.ofFinite _
  have q : Fintype.card (GaloisField 2 18) = 2^18 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 18 (by decide)]
  exact from_decoder (F:=GaloisField 2 18) q fun b m h s ι κ _ _ _ _ M N P Q u n v =>
    spent b s q m h M N P Q u n v

end MIPStar.GapFormal.HalfGap
end
