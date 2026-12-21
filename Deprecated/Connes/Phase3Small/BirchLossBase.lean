import Deprecated.Connes.Phase3Small.BirchColumnBase

/-! Fill in the hidden sign on rows 34 and 43 using one more
measurement. The visible tests control all the resulting losses. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Matrix Weft AltPort
open Win (sign side)
open Braid.Frame (table)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}
    (s : Attempt page T ε) (x : Fin 51) (y : Fin 31) (a b : I)
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

def Safe : Prop := ∀ x y, y ∈ table.choices x →
    ∀ a b, table.check x y a b = false → (spare x y = false ∨ sign a 1 = true) →
      size ((s.P x).P a*T*(s.Q y).P b) ≤ ε

def opposite (y : Fin 31) (b : I) := if page.color y = 2 then flip b else b

theorem exchange (r : spare x y = true) (z : table.check x y a b = false) :
    table.check x y (flip a) (opposite y b) = false := by
  revert x y a b
  decide +kernel

theorem retained (c : trimmed x = true) (h : y ∈ table.choices x)
    (r : spare x y = false) (v : sign a 1 = false) (z : table.check x y a b = false) :
    table.check x y 0 b = false ∧ table.check x y 2 b = false := by
  revert x y a b
  decide +kernel

theorem negative (P : Obs d) : part P 1 false = P.P 0 + P.P 2 := by
  unfold part Obs.pick Obs.eval
  rw [Fin.sum_univ_four]
  change (1:ℂ) • P.P 0 + (0:ℂ) • P.P 1 + (1:ℂ) • P.P 2 + (0:ℂ) • P.P 3 = _
  simp

end
end MIPStar.Connes.Phase3Small.Birch
