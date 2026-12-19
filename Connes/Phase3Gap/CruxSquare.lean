import Connes.Phase3Gap.CruxTurn

/-! For two steps of the rotation there is one ordinary sheet and
two crossing sheets. On a crossing sheet the two steps reduce to
one backwards step followed by the reflection. -/
namespace MIPStar.Connes.Phase3Gap.Crux
open Square Crest Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4200000
set_option maxRecDepth 32768

def matchC (X : Fin 24 → U d) (z : U d) : U d :=
  z * X 0 * z⁻¹ * (X 5)⁻¹

section
open Narrow
theorem corners (X : Fin 24 → U d) (p : 0 ≤ η)
    (commute : X 3 * X 10 = X 10 * X 3)
    (go : Bound Z η 51056 (matchC X (X 3 * X 3)) 1)
    (back : Bound Z η 4605 (matchC X (X 10 * (X 3)⁻¹)) 1) :
    Bound (state Z) η 51470
      (matchC (tripleX X) (tripleX X 3 * tripleX X 3)) 1 := by
  have a : X 3 * last X = X 10 * (X 3)⁻¹ := by
    rw [last,← mul_assoc,← mul_assoc,commute,mul_inv_cancel_right]
  have b : last X * X 3 = X 10 * (X 3)⁻¹ := by
    rw [last,inv_mul_cancel_right]
  change Bound (state Z) η 51470 (cycle X * cycle X * still (X 0) *
    (cycle X * cycle X)⁻¹ * (still (X 5))⁻¹) 1
  simp only [cycle,still,pulse_inv,pulse_mul]
  refine threeOne (a:=51056) (b:=4605) (c:=4605) p (by decide) go ?_ ?_
  · change Bound Z η 4605 (matchC X (X 3 * last X)) 1
    rw [a]
    exact back
  · change Bound Z η 4605 (matchC X (last X * X 3)) 1
    rw [b]
    exact back
end

section
open Arch
variable {X : Fin 20 → U d}

theorem commuteXZ (X : Fin 20 → U d) :
    reflect (Braid.restore X) 3 * reflect (Braid.restore X) 10 =
      reflect (Braid.restore X) 10 * reflect (Braid.restore X) 3 := by
  let M := Braid.restore X
  change Arch.move M 0 3 * Arch.move M 1 10 = Arch.move M 1 10 * Arch.move M 0 3
  simp only [Arch.move,pulse_mul]
  apply congrArg (pulse 1)
  funext i
  fin_cases i
  · change (X 9 * (X 10)⁻¹ * (X 2)⁻¹ * X 1 * (X 9)⁻¹) * X 9 =
      X 9 * ((X 10)⁻¹ * (X 2)⁻¹ * X 1)
    rw [inv_mul_cancel_right]
    simp only [mul_assoc]
  · change ((X 10)⁻¹ * (X 2)⁻¹ * X 1) * (X 9)⁻¹ =
      (X 9)⁻¹ * (X 9 * (X 10)⁻¹ * (X 2)⁻¹ * X 1 * (X 9)⁻¹)
    simp only [mul_assoc,inv_mul_cancel_left]

theorem square (p : 0 ≤ η) (h : CruxFlags.Local (Bound Z η) X (-1)) :
    Bound (Cyclic.State Z) η 51470
      (matchC (Cyclic.Lift (Braid.restore X))
        (Cyclic.Lift (Braid.restore X) 3 * Cyclic.Lift (Braid.restore X) 3)) 1 := by
  let M := Braid.restore X
  refine corners (reflect M) p (commuteXZ X) ?_ ?_
  · change Bound (state Z) η 51056
      (Arch.move M 0 3 * Arch.move M 0 3 * Arch.move M 0 0 *
        (Arch.move M 0 3 * Arch.move M 0 3)⁻¹ * (Arch.move M 0 5)⁻¹) 1
    simp only [Arch.move,pulse_mul,pulse_inv]
    refine twoOne (a:=38264) (b:=33801) p (by decide) ?_ ?_
    · let u := X 9 * (X 10)⁻¹ * (X 2)⁻¹ * X 1 * (X 9)⁻¹
      change Bound Z η 38264 (u * u * X 0 * (u * u)⁻¹ * (X 4)⁻¹) 1
      simpa only [u,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using h.t4
    · let u := (X 10)⁻¹ * (X 2)⁻¹ * X 1
      change Bound Z η 33801 (u * u * X 0 * (u * u)⁻¹ * (X 4)⁻¹) 1
      simpa only [u,mul_inv_rev,inv_inv,mul_assoc] using h.t5
  · change Bound (state Z) η 4605
      (Arch.move M 1 10 * (Arch.move M 0 3)⁻¹ * Arch.move M 0 0 *
        (Arch.move M 1 10 * (Arch.move M 0 3)⁻¹)⁻¹ * (Arch.move M 0 5)⁻¹) 1
    simp only [Arch.move,pulse_mul,pulse_inv]
    refine twoOne (a:=1515) (b:=4348) p (by decide) ?_ ?_
    · let u := X 9 * ((X 10)⁻¹ * (X 2)⁻¹ * X 1)⁻¹
      change Bound Z η 1515 (u * X 0 * u⁻¹ * (X 4)⁻¹) 1
      simpa only [u,mul_inv_rev,inv_inv,mul_assoc] using h.t6
    · let u := (X 9)⁻¹ * (X 9 * (X 10)⁻¹ * (X 2)⁻¹ * X 1 * (X 9)⁻¹)⁻¹
      change Bound Z η 4348 (u * X 0 * u⁻¹ * (X 4)⁻¹) 1
      simpa only [u,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using h.t7
end

#print axioms corners
#print axioms commuteXZ
#print axioms square
end
end MIPStar.Connes.Phase3Gap.Crux
