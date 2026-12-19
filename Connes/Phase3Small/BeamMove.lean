import Connes.Phase3Small.Granular
import Connes.Phase3Small.GrainGauge

/-! A zero low endpoint needs no preliminary shift on the right.
When it is also the left answer there is no endpoint correction. -/
namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix AltPort
open Win (sign gray colsign)
open Wide (lo)
open Nine (factor times)
open Shift (start)
open Flow (target base factor_small)
open Orbit (Transfer Moves)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε} (zG : Gauge g A B C)

def short (A B : ℝ) := A + (2+283/200)*B

def Efficient {zG : Gauge g A B C} (r : Orbit.Transfer zG) : Prop :=
  ∀ j b, lo j b = 0 → Square.Close (short A B)
    (start g * (r.moves.right j b).val) (factor • (base g j b * Shift.cell g j b))

theorem setup (ht : size T = 1) (he : 1000*A ≤ 1) :
    ∃ r : Orbit.Transfer zG, Efficient r := by
  obtain ⟨m⟩ := Orbit.available zG
  have p (j : J) (b : I) : ∃ v : U k,
      Square.Close (2*A+(2+283/200)*B) (start g * v.val)
        (factor • L (g.F (lo j b)) (base g j b * Shift.cell g j b)) ∧
      (lo j b = 0 → Square.Close (short A B)
        (start g * v.val) (factor • (base g j b * Shift.cell g j b))) := by
    by_cases e : lo j b = 0
    · obtain ⟨v,q⟩ := Turn.prepare zG j b
      have w : base g j b = start g := by unfold base; rw [e]
      rw [← w,e,g.F_zero,L_one]
      exact ⟨v,q.mono (by linarith only [zG.a]),fun _ => q⟩
    exact ⟨_,m.bob j b,fun h => False.elim (e h)⟩
  choose v hv using p
  refine ⟨⟨⟨m.left,v,m.initial,m.alice,fun j b => (hv j b).1⟩,zG.origin ht he⟩,
    fun j b => (hv j b).2⟩

def startCost (A B : ℝ) := short A B
def closeCost (A B : ℝ) := 7/4*A + 2*short A B + (283/200)*(A+B)

def price (x j : J) (a b : I) (A B C : ℝ) :=
  if lo j b = 0 then
    if x = 0 then if a = 0 then startCost A B else Orbit.initial A B
    else closeCost A B
  else Orbit.price x j b A B C

variable {zG} {r : Orbit.Transfer zG}

theorem site (efficient : Efficient r) (x j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    ∃ f : Bool, Square.Close (price x j a b A B C)
      ((r.moves.left x a).val * start g * (r.moves.right j b).val)
      (factor • (pm f • ((g.p x).P a * T * (g.q j).P b))) := by
  by_cases e : lo j b = 0
  · have q := efficient j b e
    rw [price,if_pos e]
    by_cases hx : x=0
    · subst x
      rw [if_pos rfl]
      split
      · rename_i w
        subst a
        refine ⟨false,?_⟩
        rw [r.moves.initial,show gray 0 = 0 by rfl,g.F_zero,show (1:U d).val = 1 from rfl,
          Matrix.one_mul,show pm false = 1 from rfl,one_smul]
        unfold base at q
        rw [e] at q
        exact q
      simpa only [Orbit.price,if_true] using r.moves.site _ _ _ _ h
    rw [if_neg hx]
    obtain ⟨f,t⟩ := Orbit.free zG x hx j a b h (.inr e)
    rw [e,g.F_zero,L_one] at t
    have p := (r.moves.alice x hx a).right (r.moves.right j b)
    rw [Matrix.smul_mul,Matrix.mul_assoc (target g x a)] at p
    have v := times (q.lproj ((g.p x).proj a)) 2
    rw [Matrix.mul_smul,smul_comm (2:ℂ) factor,Complex.norm_ofNat] at v
    refine ⟨f,?_⟩
    exact ((p.trans v).trans (times t factor)).mono (by
      unfold closeCost
      linarith only [mul_le_mul_of_nonneg_right factor_small (add_nonneg zG.a zG.b)])
  rw [price,if_neg e]
  exact r.moves.site _ _ _ _ h

#print axioms setup
#print axioms site
end
end MIPStar.Connes.Phase3Small.Beam
