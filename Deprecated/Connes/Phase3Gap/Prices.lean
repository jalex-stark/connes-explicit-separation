import Connes.SaberSeal
import Connes.Braid.FrameCycles
import Deprecated.Connes.BlockBias.Read
import Deprecated.Connes.Sail.Pulse

/-! The mirror cost of a restored generator is just its word length.
Separate these estimates from the costs of the restored relations in
Braid.Vector and BlockBias.SaberVector. -/
namespace MIPStar.Connes.Phase3Gap.Prices
open Square Crest
noncomputable section
set_option maxHeartbeats 1800000

open Braid in
theorem braid {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Step η Z Z (X i) (Y i)) (he : 0 ≤ η) :
    ∀ i, Step (((64:ℕ):ℝ)*η) Z Z (restore X i) (restore Y i) := by
  intro i
  fin_cases i
  · exact (moves (m 0)).weaken (j := 64) (by decide) he
  · exact (moves (m 1)).weaken (j := 64) (by decide) he
  · exact (moves (m 2)).weaken (j := 64) (by decide) he
  · exact (((((moves (m 9)).mul (moves (m 10)).inv).mul (moves (m 2)).inv).mul (moves (m
      1))).mul (moves (m 9)).inv).weaken (j := 64) (by decide) he
  · exact (moves (m 3)).weaken (j := 64) (by decide) he
  · exact (moves (m 4)).weaken (j := 64) (by decide) he
  · exact (moves (m 5)).weaken (j := 64) (by decide) he
  · exact (moves (m 6)).weaken (j := 64) (by decide) he
  · exact (moves (m 7)).weaken (j := 64) (by decide) he
  · exact (((moves (m 1)).mul (moves (m 7))).mul (moves (m 1)).inv).weaken (j := 64) (by
      decide) he
  · exact (moves (m 9)).weaken (j := 64) (by decide) he
  · exact ((((moves (m 0)).mul (moves (m 3))).mul (moves (m 0)).inv).mul (moves (m
      3)).inv).weaken (j := 64) (by decide) he
  · exact (moves (m 11)).weaken (j := 64) (by decide) he
  · exact (((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 2)).mul (moves (m 9))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 2)).mul (moves (m 5))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((((moves (m 5)).mul (moves (m 2))).mul (moves (m 9))).mul (moves (m 2)).inv).mul
      (moves (m 5)).inv).weaken (j := 64) (by decide) he
  · exact (((((((moves (m 1)).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m
      0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).weaken (j
      := 64) (by decide) he
  · exact (((moves (m 0)).mul (moves (m 0))).mul (moves (m 0))).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 3)).mul (moves (m 0))).mul (moves (m 3)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 6)).mul (moves (m 2))).mul (moves (m 6)).inv).weaken (j := 64) (by
      decide) he
  · exact (moves (m 19)).weaken (j := 64) (by decide) he
  · exact ((((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).mul (moves (m
      11))).weaken (j := 64) (by decide) he
  · exact ((moves (m 5)).mul (moves (m 3))).weaken (j := 64) (by decide) he
  · exact (moves (m 0)).weaken (j := 64) (by decide) he
  · exact (moves (m 1)).weaken (j := 64) (by decide) he
  · exact (moves (m 2)).weaken (j := 64) (by decide) he
  · exact (((moves (m 10)).inv.mul (moves (m 2)).inv).mul (moves (m 1))).weaken (j := 64)
      (by decide) he
  · exact (moves (m 3)).weaken (j := 64) (by decide) he
  · exact (moves (m 4)).weaken (j := 64) (by decide) he
  · exact (moves (m 5)).weaken (j := 64) (by decide) he
  · exact (moves (m 6)).weaken (j := 64) (by decide) he
  · exact (moves (m 7)).weaken (j := 64) (by decide) he
  · exact (((moves (m 1)).mul (moves (m 7))).mul (moves (m 1)).inv).weaken (j := 64) (by
      decide) he
  · exact (moves (m 9)).inv.weaken (j := 64) (by decide) he
  · exact ((((moves (m 0)).mul (moves (m 3))).mul (moves (m 0)).inv).mul (moves (m
      3)).inv).weaken (j := 64) (by decide) he
  · exact (moves (m 11)).weaken (j := 64) (by decide) he
  · exact (((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 2)).mul (moves (m 9)).inv).mul (moves (m 2)).inv).weaken (j := 64)
      (by decide) he
  · exact (((moves (m 2)).mul (moves (m 5))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((((moves (m 5)).mul (moves (m 2))).mul (moves (m 9)).inv).mul (moves (m
      2)).inv).mul (moves (m 5)).inv).weaken (j := 64) (by decide) he
  · exact (((((((moves (m 1)).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m
      0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).weaken (j
      := 64) (by decide) he
  · exact (((moves (m 0)).mul (moves (m 0))).mul (moves (m 0))).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 3)).mul (moves (m 0))).mul (moves (m 3)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 6)).mul (moves (m 2))).mul (moves (m 6)).inv).weaken (j := 64) (by
      decide) he
  · exact (moves (m 19)).weaken (j := 64) (by decide) he
  · exact ((((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).mul (moves (m
      11))).weaken (j := 64) (by decide) he
  · exact ((moves (m 5)).mul (moves (m 3))).weaken (j := 64) (by decide) he

open BlockBias.Saber in
theorem saber {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Step η Z Z (X i) (Y i)) (he : 0 ≤ η) :
    ∀ i, Step (((64:ℕ):ℝ)*η) Z Z (restore X i) (restore Y i) := by
  intro i
  fin_cases i
  · exact (moves (m 0)).weaken (j := 64) (by decide) he
  · exact (moves (m 1)).weaken (j := 64) (by decide) he
  · exact (moves (m 2)).weaken (j := 64) (by decide) he
  · exact (((((moves (m 9)).mul (moves (m 10)).inv).mul (moves (m 2)).inv).mul (moves (m
      1))).mul (moves (m 9)).inv).weaken (j := 64) (by decide) he
  · exact (moves (m 3)).weaken (j := 64) (by decide) he
  · exact (moves (m 4)).weaken (j := 64) (by decide) he
  · exact (moves (m 5)).weaken (j := 64) (by decide) he
  · exact (moves (m 6)).weaken (j := 64) (by decide) he
  · exact (moves (m 7)).weaken (j := 64) (by decide) he
  · exact (((moves (m 1)).mul (moves (m 7))).mul (moves (m 1)).inv).weaken (j := 64) (by
      decide) he
  · exact (moves (m 9)).weaken (j := 64) (by decide) he
  · exact ((((moves (m 0)).mul (moves (m 3))).mul (moves (m 0)).inv).mul (moves (m
      3)).inv).weaken (j := 64) (by decide) he
  · exact (moves (m 11)).weaken (j := 64) (by decide) he
  · exact (((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 2)).mul (moves (m 9))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 2)).mul (moves (m 5))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((((moves (m 5)).mul (moves (m 2))).mul (moves (m 9))).mul (moves (m 2)).inv).mul
      (moves (m 5)).inv).weaken (j := 64) (by decide) he
  · exact (((((((moves (m 1)).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m
      0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).weaken (j
      := 64) (by decide) he
  · exact (((moves (m 0)).mul (moves (m 0))).mul (moves (m 0))).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 3)).mul (moves (m 0))).mul (moves (m 3)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 6)).mul (moves (m 2))).mul (moves (m 6)).inv).weaken (j := 64) (by
      decide) he
  · exact (moves (m 19)).weaken (j := 64) (by decide) he
  · exact ((((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).mul (moves (m
      11))).weaken (j := 64) (by decide) he
  · exact ((moves (m 5)).mul (moves (m 3))).weaken (j := 64) (by decide) he
  · exact (moves (m 0)).weaken (j := 64) (by decide) he
  · exact (moves (m 1)).weaken (j := 64) (by decide) he
  · exact (moves (m 2)).weaken (j := 64) (by decide) he
  · exact (((moves (m 10)).inv.mul (moves (m 2)).inv).mul (moves (m 1))).weaken (j := 64)
      (by decide) he
  · exact (moves (m 3)).weaken (j := 64) (by decide) he
  · exact (moves (m 4)).weaken (j := 64) (by decide) he
  · exact (moves (m 5)).weaken (j := 64) (by decide) he
  · exact (moves (m 6)).weaken (j := 64) (by decide) he
  · exact (moves (m 7)).weaken (j := 64) (by decide) he
  · exact (((moves (m 1)).mul (moves (m 7))).mul (moves (m 1)).inv).weaken (j := 64) (by
      decide) he
  · exact (moves (m 9)).inv.weaken (j := 64) (by decide) he
  · exact ((((moves (m 0)).mul (moves (m 3))).mul (moves (m 0)).inv).mul (moves (m
      3)).inv).weaken (j := 64) (by decide) he
  · exact (moves (m 11)).weaken (j := 64) (by decide) he
  · exact (((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 2)).mul (moves (m 9)).inv).mul (moves (m 2)).inv).weaken (j := 64)
      (by decide) he
  · exact (((moves (m 2)).mul (moves (m 5))).mul (moves (m 2)).inv).weaken (j := 64) (by
      decide) he
  · exact (((((moves (m 5)).mul (moves (m 2))).mul (moves (m 9)).inv).mul (moves (m
      2)).inv).mul (moves (m 5)).inv).weaken (j := 64) (by decide) he
  · exact (((((((moves (m 1)).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m
      0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).weaken (j
      := 64) (by decide) he
  · exact (((moves (m 0)).mul (moves (m 0))).mul (moves (m 0))).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 3)).mul (moves (m 0))).mul (moves (m 3)).inv).weaken (j := 64) (by
      decide) he
  · exact (((moves (m 6)).mul (moves (m 2))).mul (moves (m 6)).inv).weaken (j := 64) (by
      decide) he
  · exact (moves (m 19)).weaken (j := 64) (by decide) he
  · exact ((((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).mul (moves (m
      11))).weaken (j := 64) (by decide) he
  · exact ((moves (m 5)).mul (moves (m 3))).weaken (j := 64) (by decide) he

end
end MIPStar.Connes.Phase3Gap.Prices
