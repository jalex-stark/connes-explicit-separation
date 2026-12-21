import Connes.Phase3Small.OrbitSector

/-! The outer transfer can be priced separately at each physical site.
The first row uses no Alice rounding. The phase correction in the second
row, or when the selected base corner is zero, is exact. -/
namespace MIPStar.Connes.Phase3Small.Orbit
open Square Matrix
open Win (sign colsign gray)
open Wide (lo)
open Nine (times factor)
open Shift (start)
open Flow (base target factor_small)
open Duo (Site)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε} (zG : Gauge g A B C)

def initial (A B : ℝ) := (2*A+(2+283/200)*B) + 283/200*A
def brief (A B : ℝ) := cost A B 0

def price (x j : J) (b : I) (A B C : ℝ) :=
  if x=0 then initial A B else if x=1 ∨ lo j b = 0 then brief A B else cost A B C

def units (u v : Site) : ℕ :=
  if u.1 = 0 then 33 else if u.1 = 1 ∨ lo v.1 v.2 = 0 then 66 else 88

theorem erase_phase (g : Snap T ε) (x : J) (a i : I) (e : x=1 ∨ i=0) :
    ∃ f, target g x a * (g.F i).val = pm f • target g x a := by
  by_cases h : i = 0
  · subst i
    refine ⟨false,?_⟩
    rw [g.F_zero,show (1:U d).val = 1 from rfl,Matrix.mul_one,
      show pm false = 1 from rfl,one_smul]
  have hx : x=1 := e.resolve_right h
  subst x
  obtain ⟨j,rfl⟩ := ((by decide : ∀ i, i=0 ∨ ∃ j, i=move j) i).resolve_left h
  refine ⟨sign a j,?_⟩
  rw [Snap.F,Obs.shift_move]
  exact (g.p 1).at_left _ _

include zG in
theorem free (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) (e : x=1 ∨ lo j b = 0) :
    ∃ f : Bool, Square.Close (A+B)
      ((2:ℂ) • (target g x a * L (g.F (lo j b)) (base g j b * Shift.cell g j b)))
      (pm f • (target g x a * T * Shift.cell g j b)) := by
  obtain ⟨f,q⟩ := erase_phase g x a (lo j b) e
  refine ⟨f,?_⟩
  rw [L,← Matrix.mul_assoc (target g x a),q,Matrix.smul_mul,smul_comm (2:ℂ) (pm f),
    ← Matrix.mul_assoc (target g x a)]
  exact (Gauge.double zG x hx j a b h).pm f

namespace Moves
variable {zG} (t : Moves zG)
theorem site (x j : J) (a b : I) (h : sign a j = colsign b j x) :
    ∃ f : Bool, Square.Close (price x j b A B C) ((t.left x a).val * start g * (t.right j b).val)
      (factor • (pm f • ((g.p x).P a * T * (g.q j).P b))) := by
  unfold price
  split
  · rename_i hx
    subst x
    obtain ⟨f,w⟩ := Gauge.first zG j a b h
    have p := (t.bob j b).left (g.F (gray a))
    rw [Matrix.mul_smul] at p
    refine ⟨f,?_⟩
    rw [t.initial,Matrix.mul_assoc (g.F _).val]
    exact (p.trans (times w factor)).mono (by
      unfold Orbit.initial
      linarith only [mul_le_mul_of_nonneg_right factor_small zG.a])
  rename_i hx
  split
  · rename_i e
    obtain ⟨f,w⟩ := free zG x hx j a b h e
    have p := (t.alice x hx a).right (t.right j b)
    rw [Matrix.smul_mul,Matrix.mul_assoc (target g x a)] at p
    have q := times ((t.bob j b).lproj ((g.p x).proj a)) 2
    rw [Matrix.mul_smul,smul_comm (2:ℂ) factor,Complex.norm_ofNat] at q
    refine ⟨f,?_⟩
    exact ((p.trans q).trans (times w factor)).mono (by
      unfold brief cost
      linarith only [mul_le_mul_of_nonneg_right factor_small (add_nonneg zG.a zG.b)])
  exact t.route x j a b h

#print axioms site
end Moves
end
end MIPStar.Connes.Phase3Small.Orbit
