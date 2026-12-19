import Connes.Phase3Small.WeightedLift
import Connes.Phase3Small.Walsh
import Connes.Phase3Small.TurnBob

/-! Weighted corner transport. The noninitial rows need only the
column cost and half the first-row cost for phase alignment. -/
namespace MIPStar.Connes.Phase3Small.Orbit
open Square Matrix AltPort
open Win (sign colsign gray)
open Wide (lo hi jump backjump ne locate band holds band_sum phase sign_rule)
open Nine (round_left round_right times factor modulus)
open Shift (start seed stay middle)
open Flow (base cut target factor_small diag)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε} (zG : Gauge g A B C)
include zG
structure Moves (zG : Gauge g A B C) where
  left : J → I → U d
  right : J → I → U k
  initial : ∀ a, left 0 a = g.F (gray a)
  alice : ∀ x, x ≠ 0 → ∀ a, Square.Close (7/4*A) ((left x a).val * start g)
    ((2:ℂ) • (target g x a * start g))
  bob : ∀ j b, Square.Close (2*A+(2+283/200)*B) (start g * (right j b).val)
    (factor • L (g.F (lo j b)) (base g j b * Shift.cell g j b))

theorem available : Nonempty (Moves zG) := by
  have w (x : J) (a : I) : ∃ u : U d, (x=0 → u = g.F (gray a)) ∧
      (x ≠ 0 → Square.Close (7/4*A) (u.val * start g) ((2:ℂ) • (target g x a * start g))) := by
    by_cases h : x=0
    · exact ⟨_,fun _ => rfl,fun q => False.elim (q h)⟩
    obtain ⟨u,t⟩ := Walsh.alice zG x a h
    exact ⟨u,fun q => False.elim (h q),fun _ => t⟩
  choose u hu using w
  choose v hv using Turn.bob zG
  exact ⟨⟨u,v,fun a => (hu 0 a).1 rfl,fun x h a => (hu x a).2 h,hv⟩⟩

omit zG in
def cost (A B C : ℝ) := 7/4*A + 2*(2*A+(2+283/200)*B) + (283/200)*(A+B+2*C)

namespace Moves
variable {zG} (t : Moves zG)
theorem route (x j : J) (a b : I) (h : sign a j = colsign b j x) :
    ∃ f : Bool, Square.Close (cost A B C) ((t.left x a).val * start g * (t.right j b).val)
      (factor • (pm f • ((g.p x).P a * T * (g.q j).P b))) := by
  by_cases hx : x=0
  · subst x
    obtain ⟨f,w⟩ := Gauge.first zG j a b h
    have p := (t.bob j b).left (g.F (gray a))
    rw [Matrix.mul_smul] at p
    refine ⟨f,?_⟩
    rw [t.initial,Matrix.mul_assoc (g.F _).val]
    exact (p.trans (times w factor)).mono (by
      unfold cost
      linarith only [zG.a,zG.b,zG.c,mul_le_mul_of_nonneg_right factor_small zG.a])
  obtain ⟨f,w⟩ := Gauge.shifted zG x hx j a b h
  have p := (t.alice x hx a).right (t.right j b)
  rw [Matrix.smul_mul,Matrix.mul_assoc (target g x a)] at p
  have q := times ((t.bob j b).lproj ((g.p x).proj a)) 2
  rw [Matrix.mul_smul,smul_comm (2:ℂ) factor,Complex.norm_ofNat] at q
  refine ⟨f,?_⟩
  exact ((p.trans q).trans (times w factor)).mono (by
    unfold cost
    have z : 0 ≤ A+B+2*C := by linarith only [zG.a,zG.b,zG.c]
    linarith only [mul_le_mul_of_nonneg_right factor_small z])

#print axioms route
end Moves

end
end MIPStar.Connes.Phase3Small.Orbit
