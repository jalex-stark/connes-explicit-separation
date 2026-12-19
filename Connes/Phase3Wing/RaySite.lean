import Connes.Phase3Wing.RayMoves

namespace MIPStar.Connes.Phase3Wing.Ray
open Square Matrix AltPort Phase3Small Lantern
open Win (sign colsign gray)
open Wide (lo hi locate)
open Nine (factor times)
open Phase3Small.Flow (base target)
open Phase3Small.Shift (start cell)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

def early (j : J) (b : I) := lane r (index j b) + short r j b
def middleFee (j : J) (b : I) := aliceFee r p + 2*lane r (index j b) + narrow r j b

def price (x j : J) (a b : I) :=
  if x=0 then
    if lo j b=0 ∧ a=0 then prep r j b else early r j b
  else if lo j b=0 then closeFee r p j b else
    if x=1 then middleFee r p j b else farFee r p x j b

variable {r p} (ok : Fine r)
include ok

theorem initial (j : J) (a b : I) (h : sign a j = colsign b j 0) :
    ∃ f : Bool, Square.Close (short r j b)
      (L (g.F (gray a)) (L (g.F (lo j b)) (base g j b * (gate g j b).val)))
      (factor • (pm f • ((g.p 0).P a * T * cell g j b))) := by
  rw [← Square.L_mul,g.F_mul,show (g.p 0).P a = (g.p 0).E (gray a) by
    rw [Obs.E,gray_gray]]
  rcases locate a j b h with e|e
  · refine ⟨false,?_⟩
    rw [e,plus_self,g.F_zero,L_one,show pm false = 1 from rfl,one_smul]
    exact (default_move ok _ _).mono (by unfold short remFee prep; linarith only [lane_pos r j])
  refine ⟨sign b 1,?_⟩
  rw [e,plus_flip,show plus (lo j b) (hi j b) = move j from plus_ends j (Win.side (some j) b)]
  have z := (cross ok j b).left (g.F (move j))
  have m : side g j b = L (g.F (move j)) (g.atC (hi j b)) := by
    rw [Snap.F,Obs.shift_move]; rfl
  rw [Matrix.mul_smul,Matrix.mul_smul,m,← Matrix.mul_assoc (g.F _).val (L _ _),
    show (g.F (move j)).val * L (g.F (move j)) (g.atC (hi j b)) = g.atC (hi j b) by
      change L _ (L _ _) = _
      rw [← Square.L_mul,g.F_mul,plus_self,g.F_zero,L_one]] at z
  exact z

theorem middle (j : J) (a b : I) (h : sign a j = colsign b j 1) :
    ∃ f : Bool, Square.Close (narrow r j b)
      ((2:ℂ) • (target g 1 a * L (g.F (lo j b)) (base g j b * (gate g j b).val)))
      (factor • (pm f • (target g 1 a * T * cell g j b))) := by
  obtain ⟨f,t⟩ := Orbit.erase_phase g 1 a (lo j b) (.inl rfl)
  refine ⟨f,?_⟩
  rw [L,← Matrix.mul_assoc (target g 1 a),t,Matrix.smul_mul,smul_comm (2:ℂ) (pm _),
    smul_comm factor (pm _)]
  exact (paired ok j a b h).pm _

theorem site (t : Route r p) (x j : J) (a b : I) (h : sign a j = colsign b j x) :
    ∃ f : Bool, Square.Close (price r p x j a b)
      ((t.left x a).val * start g * (t.right j b).val)
      (factor • (pm f • ((g.p x).P a * T * (g.q j).P b))) := by
  have back := t.toMoves.site ok x j a b h
  unfold price
  unfold Lantern.price at back
  by_cases hx : x=0
  · subst x
    rw [if_pos rfl] at back ⊢
    by_cases z : lo j b = 0 ∧ a = 0
    · rw [if_pos z] at back ⊢
      exact back
    rw [if_neg z]
    obtain ⟨f,w⟩ := initial ok j a b h
    refine ⟨f,?_⟩
    rw [t.initial,Matrix.mul_assoc (g.F _).val]
    exact ((t.before j b).left _).trans w
  rw [if_neg hx] at back ⊢
  by_cases e : lo j b = 0
  · rw [if_pos e] at back ⊢
    exact back
  rw [if_neg e] at back ⊢
  by_cases y : x=1
  · subst x
    rw [if_pos rfl]
    obtain ⟨f,w⟩ := middle ok j a b h
    have u := (t.alice 1 hx a).right (t.right j b)
    rw [Matrix.smul_mul,Matrix.mul_assoc (target g 1 a)] at u
    have v := times ((t.before j b).lproj ((g.p 1).proj a)) 2
    rw [Complex.norm_ofNat] at v
    exact ⟨f,(u.trans v).trans w⟩
  rw [if_neg y]
  exact back

#print axioms site
end
end MIPStar.Connes.Phase3Wing.Ray
