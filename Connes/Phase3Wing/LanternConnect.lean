import Connes.Phase3Wing.LanternTurn

/-! Retain the individual column prices when gluing corners. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small
open Win (sign colsign gray)
open Wide (lo hi jump locate holds)
open Nine (times factor)
open Phase3Small.Shift (start middle)
open Phase3Small.Flow (base target factor_small)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)
theorem connects (j : J) (b : I) :
    Square.Close (lane r j) (L (g.F (move j)) (base g j b * Phase3Small.Shift.cell g j b))
      (pm (sign b 1) • (g.atC (hi j b) * Phase3Small.Shift.cell g j b)) := by
  have w := Square.Close.rproj (relay r 1 (by decide) j (lo j b)) ((g.q j).proj b)
  have s : ((g.q j).row 1).val * (g.q j).P b = pm (sign b 1) • (g.q j).P b :=
    (g.q j).at_right _ _
  rw [jump,L,R,← g.B_move,middle,Matrix.mul_assoc,Matrix.mul_assoc,s,Matrix.mul_smul] at w
  rw [Snap.F,Obs.shift_move]
  exact w

theorem near_row (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    Square.Close (lane r j) (target g x a * (base g j b * Phase3Small.Shift.cell g j b))
      (target g x a * (g.atC (hi j b) * Phase3Small.Shift.cell g j b)) := by
  have r := (Square.Close.rproj (relay r x hx j (lo j b)) ((g.q j).proj b)).lproj ((g.p x).proj a)
  have w : (g.p x).P a * (g.u x j).val = pm (sign a j) • (g.p x).P a :=
    (g.p x).at_left _ _
  have v : (g.v x j).val * (g.q j).P b = pm (colsign b j x) • (g.q j).P b :=
    (g.q j).at_right _ _
  rw [jump,L,R,← Matrix.mul_assoc,← Matrix.mul_assoc,w,h,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc (g.atC (hi j b)),v,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_assoc] at r
  have t := r.pm (colsign b j x)
  simp only [smul_smul,pm_sq,one_smul] at t
  exact t

variable {r} (ok : Fine r)
include ok
theorem double (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    Square.Close (lane r j+tip r j) ((2:ℂ) • (target g x a * base g j b * Phase3Small.Shift.cell g j b))
      (target g x a * T * Phase3Small.Shift.cell g j b) := by
  have p := ((pair_band ok j b).rproj ((g.q j).proj b)).lproj ((g.p x).proj a)
  rw [Matrix.mul_assoc T,holds,Matrix.add_mul,Matrix.mul_add] at p
  have w := (Square.Close.refl (target g x a * (base g j b * Phase3Small.Shift.cell g j b))).add
    (near_row r x hx j a b h)
  rw [two_smul,Matrix.mul_assoc,Matrix.mul_assoc (target g x a) T]
  exact (w.trans p).mono (by linarith)

omit ok
variable (r)
theorem first (j : J) (a b : I) (h : sign a j = colsign b j 0) :
    ∃ f : Bool, Square.Close (lane r j)
      (L (g.F (gray a)) (L (g.F (lo j b)) (base g j b * Phase3Small.Shift.cell g j b)))
      (pm f • ((g.p 0).P a * T * Phase3Small.Shift.cell g j b)) := by
  rw [← Square.L_mul,g.F_mul,show (g.p 0).P a = (g.p 0).E (gray a) by
    rw [Obs.E,gray_gray]]
  rcases locate a j b h with e|e
  · refine ⟨false,?_⟩
    rw [e,plus_self,g.F_zero,L_one,show pm false = 1 from rfl,one_smul]
    exact (Square.Close.refl _).mono (lane_pos r j)
  refine ⟨sign b 1,?_⟩
  rw [e,plus_flip,show plus (lo j b) (hi j b) = move j from plus_ends j (Win.side (some j) b)]
  exact connects r j b

#print axioms first
#print axioms double
end
end MIPStar.Connes.Phase3Wing.Lantern
