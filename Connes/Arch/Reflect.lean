module

public import Connes.Arch.Program
public import Connes.Arch.Pulse
public import Connes.Narrow.Lamp

@[expose] public section
/-! Two-block reflection. The odd generators z, l, g exchange the blocks.
The two equations at each index in Seed use the corresponding shifted
coefficients. This yields Narrow.Seed, with no change to the sign. -/
namespace MIPStar.Connes.Arch

open Square Crest
noncomputable section
variable {d k : ℕ} {Z : Rect d k} {η : ℝ}

def move (X : Fin 48 → U d) (r : Phase) (i : Fin 24) : U (doubled d) :=
  pulse r ![X (Fin.castAdd 24 i),X (Fin.natAdd 24 i)]

def reflect (X : Fin 48 → U d) (i : Fin 24) : U (doubled d) :=
  move X (if i = 10 ∨ i = 14 ∨ i = 16 then 1 else 0) i

theorem match_lift {X : Fin 48 → U d} {Y : Fin 48 → U k}
    (h : ∀ i, Step η Z Z (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
    Step (2*η) (state Z) (state Z) (reflect X i) (reflect Y i) := by
  unfold reflect move
  apply pulse_step p
  intro j
  fin_cases j
  · exact h (Fin.castAdd 24 i)
  · exact h (Fin.natAdd 24 i)

private theorem span {f g : Phase → U d} (p : 0 ≤ η)
    (h : ∀ i, Bound Z η 48 (f i) (g i)) :
    Bound (state Z) (2*η) 48 (pulse 0 f) (pulse 0 g) := by
  apply (pulse_at (η:=48*η) (f:=f) (g:=g) (Z:=Z)
    (by positivity) (fun i => by simpa [Bound] using h i)).mono
  push_cast
  linarith only [p]

private theorem span_one {f : Phase → U d} (p : 0 ≤ η)
    (h : ∀ i, Bound Z η 48 (f i) 1) :
    Bound (state Z) (2*η) 48 (pulse 0 f) 1 := by
  rw [← pulse_one]
  exact span p h

private theorem span_neg {f : Phase → U d} (p : 0 ≤ η)
    (h : ∀ i, Bound Z η 48 (f i) (-1)) :
    Bound (state Z) (2*η) 48 (pulse 0 f) (-1) := by
  rw [← pulse_neg_one]
  exact span p h

set_option maxHeartbeats 3000000 in
theorem lifted {X : Fin 48 → U d} (p : 0 ≤ η) (h : Seed (Bound Z η 48) X (-1)) :
    Narrow.Seed (Bound (state Z) (2*η) 48) (reflect X) (-1) := by
  constructor
  · change Bound (state Z) (2*η) 48 (move X 0 3 * move X 0 0 * (move X 0 3)⁻¹ * (move X 0 4)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c0
    · exact h.c1
  · change Bound (state Z) (2*η) 48 (move X 0 3 * move X 0 4 * (move X 0 3)⁻¹ * (move X 0 5)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c2
    · exact h.c3
  · change Bound (state Z) (2*η) 48 (move X 0 3 * move X 1 10 * (move X 0 3)⁻¹ * (move X 1
      10)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c4
    · exact h.c5
  · change Bound (state Z) (2*η) 48 (move X 1 10 * move X 0 17 * (move X 1 10)⁻¹ * (move X 0
      17)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c6
    · exact h.c7
  · change Bound (state Z) (2*η) 48 (move X 0 1 * move X 0 5 * (move X 0 1)⁻¹ * (move X 0 6)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c8
    · exact h.c9
  · change Bound (state Z) (2*η) 48 (move X 0 1 * move X 0 2 * (move X 0 1)⁻¹ * (move X 0 7)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c10
    · exact h.c11
  · change Bound (state Z) (2*η) 48 (move X 0 17 * move X 0 17 * move X 0 17 * (move X 0 0)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c12
    · exact h.c13
  · change Bound (state Z) (2*η) 48 (move X 0 0 * move X 0 0 * move X 0 0 * (move X 0 18)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c14
    · exact h.c15
  · change Bound (state Z) (2*η) 48 (move X 0 18 * move X 0 18 * move X 0 17 * (move X 0 1)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c16
    · exact h.c17
  · change Bound (state Z) (2*η) 48 (move X 0 1 * move X 0 1 * move X 0 1) 1
    simp only [move,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c18
    · exact h.c19
  · change Bound (state Z) (2*η) 48 (move X 0 1 * move X 0 4 * (move X 0 1)⁻¹ * (move X 0 4)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c20
    · exact h.c21
  · change Bound (state Z) (2*η) 48 (move X 0 5 * move X 0 6 * (move X 0 5)⁻¹ * (move X 0 6)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c22
    · exact h.c23
  · change Bound (state Z) (2*η) 48 (move X 0 4 * move X 0 0 * (move X 0 4)⁻¹ * (move X 0 19)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c24
    · exact h.c25
  · change Bound (state Z) (2*η) 48 ((move X 0 11)⁻¹ * move X 0 0 * move X 0 11 * (move X 0
      0)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c26
    · exact h.c27
  · change Bound (state Z) (2*η) 48 (move X 0 11 * move X 0 4 * (move X 0 11)⁻¹ * (move X 0
      4)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c28
    · exact h.c29
  · change Bound (state Z) (2*η) 48 (move X 0 7 * move X 0 2 * (move X 0 7)⁻¹ * (move X 0 20)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c30
    · exact h.c31
  · change Bound (state Z) (2*η) 48 ((move X 0 8)⁻¹ * move X 0 2 * move X 0 8 * (move X 0 2)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c32
    · exact h.c33
  · change Bound (state Z) (2*η) 48 (move X 0 1 * move X 0 8 * (move X 0 1)⁻¹ * (move X 0 9)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c34
    · exact h.c35
  · change Bound (state Z) (2*η) 48 (move X 0 9 * move X 0 8 * (move X 0 9)⁻¹ * (move X 0 21)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c36
    · exact h.c37
  · change Bound (state Z) (2*η) 48 (move X 0 7 * move X 0 8 * (move X 0 7)⁻¹ * (move X 0 8)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c38
    · exact h.c39
  · change Bound (state Z) (2*η) 48 (move X 0 2 * move X 0 0 * (move X 0 2)⁻¹ * (move X 0 0)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c40
    · exact h.c41
  · change Bound (state Z) (2*η) 48 (move X 0 2 * move X 0 4 * (move X 0 2)⁻¹ * (move X 0 4)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c42
    · exact h.c43
  · change Bound (state Z) (2*η) 48 (move X 0 2 * move X 0 5 * (move X 0 2)⁻¹ * (move X 0 5)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c44
    · exact h.c45
  · change Bound (state Z) (2*η) 48 (move X 0 7 * move X 0 5 * (move X 0 7)⁻¹ * (move X 0 5)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c46
    · exact h.c47
  · change Bound (state Z) (2*η) 48 (move X 0 2 * move X 0 6 * (move X 0 2)⁻¹ * (move X 0 15)⁻¹)
      1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c48
    · exact h.c49
  · change Bound (state Z) (2*η) 48 ((move X 0 3)⁻¹ * move X 0 11 * move X 0 3 * (move X 0
      12)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c50
    · exact h.c51
  · change Bound (state Z) (2*η) 48 (move X 0 6 * move X 0 4 * (move X 0 23)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c52
    · exact h.c53
  · change Bound (state Z) (2*η) 48 (move X 0 4 * move X 0 6 * (move X 0 23)⁻¹ * (move X 0
      13)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c54
    · exact h.c55
  · change Bound (state Z) (2*η) 48 (move X 0 13 * move X 0 12 * (move X 0 22)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c56
    · exact h.c57
  · change Bound (state Z) (2*η) 48 (move X 0 12 * move X 0 13 * (move X 0 22)⁻¹ * (move X 0
      15)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c58
    · exact h.c59
  · change Bound (state Z) (2*η) 48 (move X 0 2 * move X 1 10 * (move X 0 2)⁻¹ * (move X 1
      14)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c60
    · exact h.c61
  · change Bound (state Z) (2*η) 48 (move X 0 6 * move X 1 14 * (move X 0 6)⁻¹ * (move X 1
      16)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c62
    · exact h.c63
  · change Bound (state Z) (2*η) 48 (move X 1 16 * move X 1 14 * (move X 1 16)⁻¹ * (move X 1
      14)⁻¹) (-1)
    simp only [move,pulse_inv,pulse_mul]
    apply span_neg p
    intro i
    fin_cases i
    · exact h.c64
    · exact h.c65
  · change Bound (state Z) (2*η) 48 ((move X 0 11)⁻¹ * move X 0 0 * (move X 0 19)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c66
    · exact h.c67
  · change Bound (state Z) (2*η) 48 ((move X 0 8)⁻¹ * move X 0 2 * (move X 0 20)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c68
    · exact h.c69
  · change Bound (state Z) (2*η) 48 (move X 0 7 * move X 0 8 * (move X 0 21)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c70
    · exact h.c71
  · change Bound (state Z) (2*η) 48 (move X 0 3 * move X 0 3 * move X 1 10 * (move X 0 3)⁻¹ *
      (move X 0 3)⁻¹ * (move X 1 10)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c72
    · exact h.c73
  · change Bound (state Z) (2*η) 48 (move X 1 10 * (move X 0 3)⁻¹ * (move X 0 3)⁻¹ * move X 0 0
      * move X 0 3 * move X 0 3 * (move X 1 10)⁻¹ * (move X 0 4)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c74
    · exact h.c75
  · change Bound (state Z) (2*η) 48 (move X 1 10 * (move X 0 3)⁻¹ * (move X 0 3)⁻¹ * move X 0 4
      * move X 0 3 * move X 0 3 * (move X 1 10)⁻¹ * (move X 0 5)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c76
    · exact h.c77
  · change Bound (state Z) (2*η) 48 (move X 0 3 * move X 0 3 * (move X 1 10)⁻¹ * move X 0 11 *
      move X 1 10 * (move X 0 3)⁻¹ * (move X 0 3)⁻¹ * (move X 0 12)⁻¹) 1
    simp only [move,pulse_inv,pulse_mul]
    apply span_one p
    intro i
    fin_cases i
    · exact h.c78
    · exact h.c79

#print axioms lifted
#print axioms match_lift

end
end MIPStar.Connes.Arch
