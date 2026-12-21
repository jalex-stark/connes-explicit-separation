import Connes.Arch.Read
import Deprecated.Connes.SquarePrecision
import Deprecated.Connes.Narrow.Program
import Deprecated.Connes.Arch.Program

/-! Tighten the 36 block identities in Narrow.Lamp. A uniform error on three
diagonal blocks costs at most 7/4 times the error on each block. We retain
the older, independent, estimate for matching the generators. -/
namespace MIPStar.Connes.Phase3Gap.Triple
open Square Crest Narrow AltPort
noncomputable section
variable {d k : ℕ} {Z : Rect d k} {η : ℝ}

private theorem uniform (r : Narrow.Phase) {f : Narrow.Phase → Rect d k}
    (p : 0 ≤ η) (h : ∀ i, size (f i) ≤ η) : size (turn r f) ≤ 7/4*η := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [turn_size]
  apply (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (h i) 2).trans
  simp only [Finset.sum_const,Finset.card_univ,Phase,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [sq_nonneg η]

private theorem span {f g : Phase → U d} (p : 0 ≤ η)
    (h : ∀ i, Bound Z η 48 (f i) (g i)) :
    Bound (state Z) (7/4*η) 48 (pulse 0 f) (pulse 0 g) := by
  change size (turn 0 (fun i => (f i).val) * turn 0 (fun _ => Z) -
    turn 0 (fun i => (g i).val) * turn 0 (fun _ => Z)) ≤ _
  rw [turn_mul,turn_mul,add_zero,turn_sub]
  rw [show ((48:ℕ):ℝ)*(7/4*η) = 7/4*(((48:ℕ):ℝ)*η) by ring]
  exact uniform 0 (by positivity) h

private theorem span_one {f : Phase → U d} (p : 0 ≤ η)
    (h : ∀ i, Bound Z η 48 (f i) 1) :
    Bound (state Z) (7/4*η) 48 (pulse 0 f) 1 := by
  rw [← pulse_one]
  exact span p h

private theorem positive {x : U d} (p : 0 ≤ η) (h : Bound Z η 48 x 1) :
    Bound (state Z) (7/4*η) 48 (still x) 1 := span_one p (fun _ => h)

private theorem negative {x : U d} (p : 0 ≤ η) (h : Bound Z η 48 x (-1)) :
    Bound (state Z) (7/4*η) 48 (still x) (-1) := by
  rw [← pulse_neg_one]
  exact span p (fun _ => h)

set_option maxHeartbeats 3000000 in
theorem scheme {X : Fin 24 → U d} (p : 0 ≤ η) (h : Seed (Bound Z η 48) X (-1)) :
    Scheme (Bound (state Z) (7/4*η) 48) (tripleX X) (-1) := by
  constructor
  · change Bound (state Z) (7/4*η) 48
      (cycle X * still (X 0) * (cycle X)⁻¹ * (still (X 4))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    apply span_one p
    intro t
    fin_cases t
    · exact h.c0
    · exact h.c0
    · change Bound Z η 48 (last X * X 0 * (last X)⁻¹ * (X 4)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c37
  · change Bound (state Z) (7/4*η) 48
      (cycle X * still (X 4) * (cycle X)⁻¹ * (still (X 5))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    apply span_one p
    intro t
    fin_cases t
    · exact h.c1
    · exact h.c1
    · change Bound Z η 48 (last X * X 4 * (last X)⁻¹ * (X 5)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c38
  · change Bound (state Z) (7/4*η) 48
      (cycle X * cycle X * cycle X * (still (X 10))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    apply span_one p
    intro t
    fin_cases t
    · change Bound Z η 48 (X 3 * X 3 * last X * (X 10)⁻¹) 1
      simpa only [last,mul_assoc] using h.c36
    · change Bound Z η 48 (X 3 * last X * X 3 * (X 10)⁻¹) 1
      simpa only [last,mul_assoc,inv_mul_cancel_left] using h.c2
    · change Bound Z η 48 (last X * X 3 * X 3 * (X 10)⁻¹) 1
      rw [show last X * X 3 * X 3 * (X 10)⁻¹ = 1 by unfold last; group]
      exact (Bound.same _ _ _).weaken (by decide) p
  · change Bound (state Z) (7/4*η) 48
      (still (X 10) * still (X 17) * (still (X 10))⁻¹ * (still (X 17))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c3
  · change Bound (state Z) (7/4*η) 48
      (still (X 1) * still (X 5) * (still (X 1))⁻¹ * (still (X 6))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c4
  · change Bound (state Z) (7/4*η) 48
      (still (X 1) * still (X 2) * (still (X 1))⁻¹ * (still (X 7))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c5
  · change Bound (state Z) (7/4*η) 48
      (still (X 17) * still (X 17) * still (X 17) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c6
  · change Bound (state Z) (7/4*η) 48
      (still (X 0) * still (X 0) * still (X 0) * (still (X 18))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c7
  · change Bound (state Z) (7/4*η) 48
      (still (X 18) * still (X 18) * still (X 17) * (still (X 1))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c8
  · change Bound (state Z) (7/4*η) 48
      (still (X 1) * still (X 1) * still (X 1)) 1
    rw [still_mul,still_mul]
    exact positive p h.c9
  · change Bound (state Z) (7/4*η) 48
      (still (X 1) * still (X 4) * (still (X 1))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c10
  · change Bound (state Z) (7/4*η) 48
      (still (X 5) * still (X 6) * (still (X 5))⁻¹ * (still (X 6))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c11
  · change Bound (state Z) (7/4*η) 48
      (still (X 4) * still (X 0) * (still (X 4))⁻¹ * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c12
  · change Bound (state Z) (7/4*η) 48
      ((still (X 11))⁻¹ * still (X 0) * still (X 11) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c13
  · change Bound (state Z) (7/4*η) 48
      (still (X 11) * still (X 4) * (still (X 11))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c14
  · change Bound (state Z) (7/4*η) 48
      (still (X 7) * still (X 2) * (still (X 7))⁻¹ * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c15
  · change Bound (state Z) (7/4*η) 48
      ((still (X 8))⁻¹ * still (X 2) * still (X 8) * (still (X 2))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c16
  · change Bound (state Z) (7/4*η) 48
      (still (X 1) * still (X 8) * (still (X 1))⁻¹ * (still (X 9))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c17
  · change Bound (state Z) (7/4*η) 48
      (still (X 9) * still (X 8) * (still (X 9))⁻¹ * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c18
  · change Bound (state Z) (7/4*η) 48
      (still (X 7) * still (X 8) * (still (X 7))⁻¹ * (still (X 8))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c19
  · change Bound (state Z) (7/4*η) 48
      (still (X 2) * still (X 0) * (still (X 2))⁻¹ * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c20
  · change Bound (state Z) (7/4*η) 48
      (still (X 2) * still (X 4) * (still (X 2))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c21
  · change Bound (state Z) (7/4*η) 48
      (still (X 2) * still (X 5) * (still (X 2))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c22
  · change Bound (state Z) (7/4*η) 48
      (still (X 7) * still (X 5) * (still (X 7))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c23
  · change Bound (state Z) (7/4*η) 48
      (still (X 2) * still (X 6) * (still (X 2))⁻¹ * (still (X 15))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c24
  · change Bound (state Z) (7/4*η) 48
      ((cycle X)⁻¹ * still (X 11) * cycle X * (still (X 12))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    apply span_one p
    intro t
    fin_cases t
    · change Bound Z η 48 ((last X)⁻¹ * X 11 * last X * (X 12)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c39
    · exact h.c25
    · exact h.c25
  · change Bound (state Z) (7/4*η) 48
      (still (X 6) * still (X 4) * (still (X 23))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c26
  · change Bound (state Z) (7/4*η) 48
      (still (X 4) * still (X 6) * (still (X 23))⁻¹ * (still (X 13))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c27
  · change Bound (state Z) (7/4*η) 48
      (still (X 13) * still (X 12) * (still (X 22))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c28
  · change Bound (state Z) (7/4*η) 48
      (still (X 12) * still (X 13) * (still (X 22))⁻¹ * (still (X 15))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c29
  · change Bound (state Z) (7/4*η) 48
      (still (X 2) * still (X 10) * (still (X 2))⁻¹ * (still (X 14))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c30
  · change Bound (state Z) (7/4*η) 48
      (still (X 6) * still (X 14) * (still (X 6))⁻¹ * (still (X 16))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c31
  · change Bound (state Z) (7/4*η) 48
      (still (X 16) * still (X 14) * (still (X 16))⁻¹ * (still (X 14))⁻¹) (-1)
    simp only [still_inv,still_mul]
    exact negative p h.c32
  · change Bound (state Z) (7/4*η) 48
      ((still (X 11))⁻¹ * still (X 0) * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c33
  · change Bound (state Z) (7/4*η) 48
      ((still (X 8))⁻¹ * still (X 2) * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c34
  · change Bound (state Z) (7/4*η) 48
      (still (X 7) * still (X 8) * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact positive p h.c35

end
end MIPStar.Connes.Phase3Gap.Triple
