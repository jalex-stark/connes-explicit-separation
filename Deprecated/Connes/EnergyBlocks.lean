import Connes.EnergyBlocks
import Deprecated.Connes.SquarePrecision

/-! Declarations formerly in `Connes.EnergyBlocks` that no main theorem uses. -/

/-! ENERGY §1. Orthogonal splitting of the entire squared loss of
a supported pair. No factor counting answers appears. -/
namespace MIPStar.Connes.Energy

open Matrix Finset AltPort Square
noncomputable section

variable {d k : ℕ}

variable {n m a b : ℕ} {X Y : Type} (s : FiniteSpec n m a b X Y)
  {p : Corr (Fin n) (Fin m) (Fin a) (Fin b)}

theorem charge {w a : ℕ} (S : FiniteSpec n m 4 4 X Y) {q : Corr (Fin n) (Fin m) I I}
    (hp : q.IsProb) {x : X} {y : Y} (h : (x,y) ∈ S.pairs)
    (hw : S.pairs.length ≤ 2^w) (hl : 1-S.played.winProb q ≤ Crown.tiny (a*2+w)) :
    missProb S.played q (S.x x) (S.y y) ≤ Crown.tiny a ^ 2 := by
  apply (charged S hp h).trans
  rw [Crown.tiny_pow]
  apply le_trans _ (Crown.tiny_mul (m := w) (n := a*2+w) (by omega))
  exact mul_le_mul (by exact_mod_cast hw) hl
    (sub_nonneg.mpr (S.played.winProb_le_one hp)) (by positivity)

#print axioms charge
end
end MIPStar.Connes.Energy
