import Connes.Phase3Wing.Wisp
import Connes.Phase3Wing.WispFlags

/-! Retain the four independent error bounds through both block lifts. -/
namespace MIPStar.Connes.Phase3Wing.Wisp
open Phase3Gap
open Square Crest Twine Cyclic Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

structure Twice (R : ℕ → U d → U d → Prop) (z a r : U d) : Prop where
  order : R 147656 (a^19) 1
  ra : R 15183 (r*a*r⁻¹*a⁻¹) 1
  ja : R 5922 (z*a*z⁻¹*a⁻¹) 1
  jr : R 49692 (z*r*z⁻¹*r⁻¹) 1

structure Final (R : ℕ → U d → U d → Prop) (z a r : U d) : Prop where
  order : R 255748 (a^19) 1
  ra : R 26298 (r*a*r⁻¹*a⁻¹) 1
  ja : R 10258 (z*a*z⁻¹*a⁻¹) 1
  jr : R 86070 (z*r*z⁻¹*r⁻¹) 1

section
open Arch
theorem diag_add (a b : U d) : diag a * diag b = diag (a*b) := by
  simp only [diag,pulse_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem diag_pow (a : U d) (i : ℕ) : (diag a)^(i+1) = diag (a^(i+1)) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,ih,diag_add,← pow_succ]

theorem reverse {a z : U d} {w : U k} {i j : ℕ}
    (h : Bound Z η i (z*a*z⁻¹*a⁻¹) 1) (g : Moves Z η j z w) :
    Bound Z η (i+2*j) (z⁻¹*a*(z⁻¹)⁻¹*a⁻¹) 1 := by
  convert (h.conjugate g.inv).flip using 1
  group

theorem mirror_turn {X : Fin 20 → U d} {Y : Fin 20 → U k} (p : 0 ≤ η)
    (h : WispFlags.Local (Bound Z η) X (-1))
    (m : ∀ i, Moves Z η (RushWing.fee i) (X i) (Y i)) :
    Twice (Bound (state Z) η) (swap (X 9) (X 9)⁻¹) (diag (X 0)) (diag (X 1)) := by
  constructor
  · rw [diag_pow _ 18]
    unfold diag
    refine twoOne (a:=104408) (b:=104408) p (by decide) ?_ ?_
    · exact h.t0
    · exact h.t0
  · simp only [diag,pulse_inv,pulse_mul]
    refine twoOne (a:=10736) (b:=10736) p (by decide) ?_ ?_
    · exact h.t1
    · exact h.t1
  · simp only [Cyclic.swap,diag,pulse_inv,pulse_mul]
    refine twoOne (a:=4158) (b:=4216) p (by decide) ?_ ?_
    · exact h.t2
    · exact reverse h.t2 (m 9)
  · simp only [Cyclic.swap,diag,pulse_inv,pulse_mul]
    refine twoOne (a:=35108) (b:=35166) p (by decide) ?_ ?_
    · exact h.t3
    · exact reverse h.t3 (m 9)
end

section
open Narrow
theorem still_pow (a : U d) (i : ℕ) : (still a)^(i+1) = still (a^(i+1)) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,ih,still_mul,← pow_succ]

theorem turn {a z r : U d} (p : 0 ≤ η) (f : Twice (Bound Z η) z a r) :
    Final (Bound (state Z) η) (still z) (still a) (still r) := by
  constructor
  · rw [still_pow _ 18]
    exact threeOne (a:=147656) (b:=147656) (c:=147656) (f:=fun _ => _) p (by decide)
      f.order f.order f.order
  · simp only [still_inv,still_mul]
    exact threeOne (a:=15183) (b:=15183) (c:=15183) (f:=fun _ => _) p (by decide)
      f.ra f.ra f.ra
  · simp only [still_inv,still_mul]
    exact threeOne (a:=5922) (b:=5922) (c:=5922) (f:=fun _ => _) p (by decide)
      f.ja f.ja f.ja
  · simp only [still_inv,still_mul]
    exact threeOne (a:=49692) (b:=49692) (c:=49692) (f:=fun _ => _) p (by decide)
      f.jr f.jr f.jr
end

theorem recover {X : Fin 20 → U d} {Y : Fin 20 → U k} (p : 0 ≤ η)
    (h : WispFlags.Local (Bound Z η) X (-1))
    (m : ∀ i, Moves Z η (RushWing.fee i) (X i) (Y i)) :
    let V := Lift (restore X)
    Final (Bound (State Z) η) (V 10) (V 0) (V 1) :=
  turn p (mirror_turn p h m)

#print axioms recover
end
end MIPStar.Connes.Phase3Wing.Wisp
