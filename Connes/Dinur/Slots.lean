import Connes.Fold65Table
import Mathlib.Tactic.Linarith

/-! Finite checks used in the equality-only version of Fold65. -/
namespace MIPStar.Connes.Dinur
open Square Win Fold65
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def splitPair (x : Fin 65) (j : J) : Bool :=
  (table.slot x j 0).map Prod.fst != (table.slot x j 1).map Prod.fst

def gates := (List.finRange 65).flatMap fun x =>
  ((List.finRange 3).filter fun j => splitPair x j).map (x, ·)

def sampled (x : Fin 65) (y : Fin 45) : Bool :=
  splitPair x (table.color y)

theorem gate_count : gates.length = 56 := by decide +kernel

/-- A first-row answer identifies one physical side in every color. -/
def corner (j : J) (a : I) : K :=
  if gray a = (ends j 0).1 ∨ gray a = (ends j 0).2 then 0 else 1

theorem physical_partition : ∀ j a p,
    (gray a = (ends j p).1 ∨ gray a = (ends j p).2) ↔ corner j a = p := by
  decide +kernel

#print axioms gate_count
#print axioms physical_partition
end MIPStar.Connes.Dinur
