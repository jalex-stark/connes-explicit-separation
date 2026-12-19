import Connes.Phase3Wing.LanternConnect

/-! For a zero low endpoint, make the right move first. Its cost
then carries coefficient one, and the left move carries only √2. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small
open Win (sign colsign gray)
open Wide (lo)
open Nine (times factor)
open Phase3Small.Shift (start cell)
open Phase3Small.Flow (base target factor_small)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

def initialFee (j : J) (b : I) :=
  lane r (index j b) + prep r j b + (283/200)*lane r j

def closeFee (j : J) (b : I) :=
  prep r j b + (283/200)*(aliceFee r p + lane r j + tip r j)

def farFee (x j : J) (b : I) :=
  aliceFee r p + 2*rightFee r x j b + (283/200)*(lane r j + tip r j)

def price (x j : J) (a b : I) :=
  if x=0 then
    if lo j b=0 ∧ a=0 then prep r j b else initialFee r j b
  else if lo j b=0 then closeFee r p j b else farFee r p x j b

variable {r p} (t : Moves r p) (ok : Fine r)

namespace Moves

theorem bob (j : J) (b : I) :
    Square.Close (lane r (index j b) + prep r j b) (start g * (t.right j b).val)
      (factor • L (g.F (lo j b)) (base g j b * cell g j b)) := by
  by_cases e : lo j b = 0
  · rw [e,g.F_zero,L_one]
    exact (t.stay j b e).mono (le_add_of_nonneg_left (lane_pos _ _))
  have h := t.turn 1 (by decide) j b e
  rw [rightFee,extra,if_neg (by decide : (1:J) ≠ 2),add_zero,phase,
    if_neg (by decide : (1:J) ≠ 2),show pm false = 1 from rfl,one_smul] at h
  rw [← move_index j b e,Snap.F,Obs.shift_move]
  exact h

include ok

theorem free (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) (m : J) :
    ∃ f, Square.Close (lane r j + tip r j)
      ((2:ℂ) • (target g x a * (pm (phase x m) • L (g.u x m) (base g j b * cell g j b))))
      (pm f • (target g x a * T * cell g j b)) := by
  have w : target g x a * (g.u x m).val = pm (sign a m) • target g x a :=
    (g.p x).at_left _ _
  refine ⟨phase x m ^^ sign a m,?_⟩
  rw [L,Matrix.mul_smul,← Matrix.mul_assoc (target g x a),w,Matrix.smul_mul,
    smul_smul (pm _) (pm _),← pm_xor,smul_comm (2:ℂ) (pm _),← Matrix.mul_assoc (target g x a)]
  exact (double ok x hx j a b h).pm _

set_option maxHeartbeats 500000 in
theorem site (x j : J) (a b : I) (h : sign a j = colsign b j x) :
    ∃ f : Bool, Square.Close (price r p x j a b)
      ((t.left x a).val * start g * (t.right j b).val)
      (factor • (pm f • ((g.p x).P a * T * (g.q j).P b))) := by
  unfold price
  by_cases hx : x=0
  · subst x
    rw [if_pos rfl]
    split
    · rename_i e
      obtain ⟨e,rfl⟩ := e
      refine ⟨false,?_⟩
      rw [t.initial,show gray 0 = 0 by rfl,g.F_zero,show (1:U d).val = 1 from rfl,
        Matrix.one_mul,show pm false = 1 from rfl,one_smul]
      have q := t.stay j b e
      unfold base at q
      rw [e] at q
      exact q
    obtain ⟨f,w⟩ := first r j a b h
    have q := (t.bob j b).left (g.F (gray a))
    rw [Matrix.mul_smul] at q
    refine ⟨f,?_⟩
    rw [t.initial,Matrix.mul_assoc (g.F _).val]
    exact (q.trans (times w factor)).mono (by
      unfold initialFee
      linarith only [mul_le_mul_of_nonneg_right factor_small (lane_pos r j)])
  rw [if_neg hx]
  by_cases e : lo j b = 0
  · rw [if_pos e]
    refine ⟨false,?_⟩
    rw [show pm false = 1 from rfl,one_smul,Matrix.mul_assoc (t.left _ _).val]
    have q := (t.stay j b e).left (t.left x a)
    have t₁ := (t.alice x hx a).rproj ((g.q j).proj b)
    rw [Matrix.smul_mul,← show base g j b = start g by unfold base; rw [e]] at t₁
    rw [Matrix.mul_smul,← Matrix.mul_assoc (t.left x a).val (base g j b)] at q
    have u := t₁.trans (double ok x hx j a b h)
    exact (q.trans (times u factor)).mono (by
      unfold closeFee
      linarith only [mul_le_mul_of_nonneg_right factor_small
        (add_nonneg (fee_pos r p) (add_nonneg (lane_pos r j) (tip_pos r j)))])
  rw [if_neg e]
  obtain ⟨f,w⟩ := free ok x hx j a b h (index j b)
  have u := (t.alice x hx a).right (t.right j b)
  rw [Matrix.smul_mul,Matrix.mul_assoc (target g x a)] at u
  have v := times ((t.turn x hx j b e).lproj ((g.p x).proj a)) 2
  rw [Matrix.mul_smul,smul_comm (2:ℂ) factor,Complex.norm_ofNat] at v
  refine ⟨f,?_⟩
  exact ((u.trans v).trans (times w factor)).mono (by
    unfold farFee
    linarith only [mul_le_mul_of_nonneg_right factor_small (add_nonneg (lane_pos r j) (tip_pos r j))])

#print axioms site
end Moves
end
end MIPStar.Connes.Phase3Wing.Lantern
