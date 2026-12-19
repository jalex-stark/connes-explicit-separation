import Connes.Phase3Gap.Granite
import Connes.Phase3Gap.GraniteFlags

/-! Retain the four independent error bounds through both block lifts. -/
namespace MIPStar.Connes.Phase3Gap.Granite
open Square Crest Braid Cyclic Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

structure Twice (R : ℕ → U d → U d → Prop) (z a r : U d) : Prop where
  order : R 49695 (a^19) 1
  ra : R 5182 (r*a*r⁻¹*a⁻¹) 1
  ja : R 4479 (z*a*z⁻¹*a⁻¹) 1
  jr : R 41713 (z*r*z⁻¹*r⁻¹) 1

structure Final (R : ℕ → U d → U d → Prop) (z a r : U d) : Prop where
  order : R 86075 (a^19) 1
  ra : R 8976 (r*a*r⁻¹*a⁻¹) 1
  ja : R 7758 (z*a*z⁻¹*a⁻¹) 1
  jr : R 72250 (z*r*z⁻¹*r⁻¹) 1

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
    (h : GraniteFlags.Local (Bound Z η) X (-1))
    (m : ∀ i, Moves Z η (LaneBraid.fee i) (X i) (Y i)) :
    Twice (Bound (state Z) η) (swap (X 9) (X 9)⁻¹) (diag (X 0)) (diag (X 1)) := by
  constructor
  · rw [diag_pow _ 18]
    unfold diag
    refine twoOne (a:=35139) (b:=35139) p (by decide) ?_ ?_
    · exact h.t0
    · exact h.t0
  · simp only [diag,pulse_inv,pulse_mul]
    refine twoOne (a:=3664) (b:=3664) p (by decide) ?_ ?_
    · exact h.t1
    · exact h.t1
  · simp only [Cyclic.swap,diag,pulse_inv,pulse_mul]
    refine twoOne (a:=3057) (b:=3273) p (by decide) ?_ ?_
    · exact h.t2
    · exact reverse h.t2 (m 9)
  · simp only [Cyclic.swap,diag,pulse_inv,pulse_mul]
    refine twoOne (a:=29387) (b:=29603) p (by decide) ?_ ?_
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
    exact threeOne (a:=49695) (b:=49695) (c:=49695) (f:=fun _ => _) p (by decide)
      f.order f.order f.order
  · simp only [still_inv,still_mul]
    exact threeOne (a:=5182) (b:=5182) (c:=5182) (f:=fun _ => _) p (by decide)
      f.ra f.ra f.ra
  · simp only [still_inv,still_mul]
    exact threeOne (a:=4479) (b:=4479) (c:=4479) (f:=fun _ => _) p (by decide)
      f.ja f.ja f.ja
  · simp only [still_inv,still_mul]
    exact threeOne (a:=41713) (b:=41713) (c:=41713) (f:=fun _ => _) p (by decide)
      f.jr f.jr f.jr
end

theorem recover {X : Fin 20 → U d} {Y : Fin 20 → U k} (p : 0 ≤ η)
    (h : GraniteFlags.Local (Bound Z η) X (-1))
    (m : ∀ i, Moves Z η (LaneBraid.fee i) (X i) (Y i)) :
    let V := Lift (restore X)
    Final (Bound (State Z) η) (V 10) (V 0) (V 1) :=
  turn p (mirror_turn p h m)

#print axioms recover
end
end MIPStar.Connes.Phase3Gap.Granite
