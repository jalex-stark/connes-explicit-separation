import Connes.FreshGap.Bill
import Connes.FoldBack.Plain
import Connes.JointTest.Seed
import Connes.TallGap.Test
import Connes.TallGap.Amount
import Connes.Radius.Transport
import Connes.Radius.Bills

/-! Keep the matrix aspect ratio as an explicit scalar in the charge
from FreshGap.amount. It cancels when the algebra is compressed. -/
namespace MIPStar.Connes.FullCap

open AltPort Matrix Finset

open Refine (Channel)
open TallGap (Tuned)
open HalfStack (Stage)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

noncomputable def price (d m : ℕ) (b : ℝ) : ℝ := d / (m:ℝ) * b

theorem price_pos {d m : ℕ} [NeZero m] [NeZero d] {b : ℝ} (hb : 0 < b) :
    0 < price d m b :=
  mul_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos d)) (Nat.cast_pos.mpr (NeZero.pos m))) hb

theorem identity {d m : ℕ} [NeZero m] (b : ℝ) :
    (m:ℝ) * (4 * (4 * price d m b)) = (d:ℝ) * (4 * (4*b)) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  unfold price
  field_simp

variable {d h n m j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e D g b : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν}
variable (w : Tuned c) (r : Stage s j a e) (C : Stack.Column U r.P m)

end MIPStar.Connes.FullCap
