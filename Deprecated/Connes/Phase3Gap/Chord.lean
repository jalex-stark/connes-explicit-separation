import Connes.Phase3Gap.Chord
import Deprecated.Connes.Phase3Gap.Sheet

/-! Declarations formerly in `Connes.Phase3Gap.Chord` that no main theorem uses. -/

/-! Use a separate price for the relations which the chord identities use.
The field subscripts agree with the original Arch and Crest structures. -/
namespace MIPStar.Connes.Phase3Gap.Chord
open Square Crest
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 16384

variable {G : Type} [Group G]

variable {d k : ℕ} {η : ℝ} {Z : Rect d k}

section
open Arch

theorem mirror {X : Fin 48 → U d} (p : 0 ≤ η) (h : Pair (Bound Z η 48) X (-1)) :
    Single (Bound (state Z) (2*η) 48) (reflect X) (-1) := by
  constructor
  · change Bound (state Z) (2*η) 48 (move X 0 1 * move X 0 2 * (move X 0 1)⁻¹ * (move X 0 7)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c10
    · exact h.c11
  · change Bound (state Z) (2*η) 48 (move X 0 1 * move X 0 1 * move X 0 1) 1
    simp only [Arch.move,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c18
    · exact h.c19
  · change Bound (state Z) (2*η) 48 (move X 0 4 * move X 0 0 * (move X 0 4)⁻¹ * (move X 0 19)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c24
    · exact h.c25
  · change Bound (state Z) (2*η) 48 (move X 0 7 * move X 0 2 * (move X 0 7)⁻¹ * (move X 0 20)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c30
    · exact h.c31
  · change Bound (state Z) (2*η) 48 ((move X 0 8)⁻¹ * move X 0 2 * move X 0 8 * (move X 0 2)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c32
    · exact h.c33
  · change Bound (state Z) (2*η) 48 (move X 0 1 * move X 0 8 * (move X 0 1)⁻¹ * (move X 0 9)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c34
    · exact h.c35
  · change Bound (state Z) (2*η) 48 (move X 0 9 * move X 0 8 * (move X 0 9)⁻¹ * (move X 0 21)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c36
    · exact h.c37
  · change Bound (state Z) (2*η) 48 (move X 0 7 * move X 0 5 * (move X 0 7)⁻¹ * (move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c46
    · exact h.c47
  · change Bound (state Z) (2*η) 48 ((move X 0 11)⁻¹ * move X 0 0 * (move X 0 19)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c66
    · exact h.c67
  · change Bound (state Z) (2*η) 48 ((move X 0 8)⁻¹ * move X 0 2 * (move X 0 20)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c68
    · exact h.c69
  · change Bound (state Z) (2*η) 48 (move X 0 7 * move X 0 8 * (move X 0 21)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    apply Cyclic.twice p
    intro i
    fin_cases i
    · exact h.c70
    · exact h.c71

end

section
open Narrow
theorem lift {X : Fin 24 → U d} (p : 0 ≤ η) (h : Single (Bound Z η 48) X (-1)) :
    Single (Bound (state Z) (2*η) 48) (tripleX X) (-1) := by
  constructor
  · change Bound (state Z) (2*η) 48
      (still (X 1) * still (X 2) * (still (X 1))⁻¹ * (still (X 7))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c5
  · change Bound (state Z) (2*η) 48
      (still (X 1) * still (X 1) * still (X 1)) 1
    rw [still_mul,still_mul]
    exact Cyclic.repeat_three p h.c9
  · change Bound (state Z) (2*η) 48
      (still (X 4) * still (X 0) * (still (X 4))⁻¹ * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c12
  · change Bound (state Z) (2*η) 48
      (still (X 7) * still (X 2) * (still (X 7))⁻¹ * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c15
  · change Bound (state Z) (2*η) 48
      ((still (X 8))⁻¹ * still (X 2) * still (X 8) * (still (X 2))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c16
  · change Bound (state Z) (2*η) 48
      (still (X 1) * still (X 8) * (still (X 1))⁻¹ * (still (X 9))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c17
  · change Bound (state Z) (2*η) 48
      (still (X 9) * still (X 8) * (still (X 9))⁻¹ * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c18
  · change Bound (state Z) (2*η) 48
      (still (X 7) * still (X 5) * (still (X 7))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c23
  · change Bound (state Z) (2*η) 48
      ((still (X 11))⁻¹ * still (X 0) * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c33
  · change Bound (state Z) (2*η) 48
      ((still (X 8))⁻¹ * still (X 2) * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c34
  · change Bound (state Z) (2*η) 48
      (still (X 7) * still (X 8) * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact Cyclic.repeat_three p h.c35

end

theorem apply_lifts {X : Fin 48 → U d} (p : 0 ≤ η) (h : Pair (Bound Z η 3072) X (-1)) :
    Single (Bound (Cyclic.State Z) (Cyclic.fine η) 48) (Cyclic.Lift X) (-1) := by
  rw [show Bound Z η 3072 = Bound Z (64*η) 48 by
    unfold Bound
    push_cast
    rw [show (3072:ℝ)*η = 48*(64*η) by ring]] at h
  exact lift (by positivity) (mirror (by positivity) h)

variable {X : Fin 24 → U d} {Y : Fin 24 → U k}
  (m : ∀ i, Moves Z η 1 (X i) (Y i)) (h : Single (Bound Z η 48) X (-1))

include h

include m

#print axioms apply_lifts

end
end MIPStar.Connes.Phase3Gap.Chord
