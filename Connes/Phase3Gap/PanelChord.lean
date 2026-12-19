import Connes.Phase3Gap.PanelTriple

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Gap.Panels
open Square Crest Chord
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

section
open Arch

theorem bothChords {X : Fin 48 → U d} (p : 0 ≤ η) (h : Pair (Bound Z η 48) X (-1)) :
    Single (Bound (state Z) η 72) (reflect X) (-1) := by
  constructor
  · change Bound (state Z) η 72 (move X 0 1 * move X 0 2 * (move X 0 1)⁻¹ * (move X 0 7)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c10
    · exact h.c11
  · change Bound (state Z) η 72 (move X 0 1 * move X 0 1 * move X 0 1) 1
    simp only [Arch.move,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c18
    · exact h.c19
  · change Bound (state Z) η 72 (move X 0 4 * move X 0 0 * (move X 0 4)⁻¹ * (move X 0 19)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c24
    · exact h.c25
  · change Bound (state Z) η 72 (move X 0 7 * move X 0 2 * (move X 0 7)⁻¹ * (move X 0 20)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c30
    · exact h.c31
  · change Bound (state Z) η 72 ((move X 0 8)⁻¹ * move X 0 2 * move X 0 8 * (move X 0 2)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c32
    · exact h.c33
  · change Bound (state Z) η 72 (move X 0 1 * move X 0 8 * (move X 0 1)⁻¹ * (move X 0 9)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c34
    · exact h.c35
  · change Bound (state Z) η 72 (move X 0 9 * move X 0 8 * (move X 0 9)⁻¹ * (move X 0 21)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c36
    · exact h.c37
  · change Bound (state Z) η 72 (move X 0 7 * move X 0 5 * (move X 0 7)⁻¹ * (move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c46
    · exact h.c47
  · change Bound (state Z) η 72 ((move X 0 11)⁻¹ * move X 0 0 * (move X 0 19)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c66
    · exact h.c67
  · change Bound (state Z) η 72 ((move X 0 8)⁻¹ * move X 0 2 * (move X 0 20)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c68
    · exact h.c69
  · change Bound (state Z) η 72 (move X 0 7 * move X 0 8 * (move X 0 21)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=48) (b:=48) p (by decide) ?_ ?_
    · exact h.c70
    · exact h.c71

end

section
open Narrow
theorem allChords {X : Fin 24 → U d} (p : 0 ≤ η) (h : Single (Bound Z η 72) X (-1)) :
    Single (Bound (state Z) η 126) (tripleX X) (-1) := by
  constructor
  · change Bound (state Z) η 126
      (still (X 1) * still (X 2) * (still (X 1))⁻¹ * (still (X 7))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c5
  · change Bound (state Z) η 126
      (still (X 1) * still (X 1) * still (X 1)) 1
    rw [still_mul,still_mul]
    exact stillOne p h.c9
  · change Bound (state Z) η 126
      (still (X 4) * still (X 0) * (still (X 4))⁻¹ * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c12
  · change Bound (state Z) η 126
      (still (X 7) * still (X 2) * (still (X 7))⁻¹ * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c15
  · change Bound (state Z) η 126
      ((still (X 8))⁻¹ * still (X 2) * still (X 8) * (still (X 2))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c16
  · change Bound (state Z) η 126
      (still (X 1) * still (X 8) * (still (X 1))⁻¹ * (still (X 9))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c17
  · change Bound (state Z) η 126
      (still (X 9) * still (X 8) * (still (X 9))⁻¹ * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c18
  · change Bound (state Z) η 126
      (still (X 7) * still (X 5) * (still (X 7))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c23
  · change Bound (state Z) η 126
      ((still (X 11))⁻¹ * still (X 0) * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c33
  · change Bound (state Z) η 126
      ((still (X 8))⁻¹ * still (X 2) * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c34
  · change Bound (state Z) η 126
      (still (X 7) * still (X 8) * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c35

end

#print axioms allChords
end
end MIPStar.Connes.Phase3Gap.Panels
