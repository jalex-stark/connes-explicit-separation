import Connes.Phase3Wing.RayShift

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

structure Route (r : Gauge g A B C) (p : Sector.Peak r.ρ) extends Moves r p where
  before : ∀ j b, Square.Close (lane r (index j b)) (start g * (right j b).val)
    (L (g.F (lo j b)) (base g j b * (gate g j b).val))

theorem before (j : J) (b : I) :
    Square.Close (lane r (index j b)) (R (g.B (lo j b)*gate g j b) (start g))
      (L (g.F (lo j b)) (base g j b * (gate g j b).val)) := by
  rw [Square.R_mul,L,← Matrix.mul_assoc]
  apply Square.Close.right
  by_cases e : lo j b = 0
  · rw [base,e,show g.B 0 = 1 from rfl,R_one,g.F_zero,show (1:U d).val = 1 from rfl,Matrix.one_mul]
    exact (Square.Close.refl _).mono (lane_pos _ _)
  have h := shift r 1 (index j b) (by decide)
  rw [move_index j b e,extra,if_neg (by decide : (1:J) ≠ 2),add_zero,phase,
    if_neg (by decide : (1:J) ≠ 2),show pm false = 1 from rfl,one_smul] at h
  rw [← move_index j b e,Snap.F,Obs.shift_move,move_index j b e]
  exact h

theorem route (ok : Fine r) : Nonempty (Route r p) := by
  have w (x : J) (a : I) : ∃ u : U d, (x=0 → u = g.F (gray a)) ∧
      (x ≠ 0 → Square.Close (aliceFee r p) (u.val * start g) ((2:ℂ) • (target g x a * start g))) := by
    by_cases h : x=0
    · exact ⟨_,fun _ => rfl,fun q => False.elim (q h)⟩
    obtain ⟨u,t⟩ := alice r p x a h
    exact ⟨u,fun q => False.elim (h q),fun _ => t⟩
  choose u hu using w
  let v := gate g
  have hv := default_move ok
  refine ⟨⟨⟨u,fun j b => g.B (lo j b) * v j b,
    fun a => (hu 0 a).1 rfl,fun x h a => (hu x a).2 h,?_,?_⟩,before r⟩⟩
  · intro j b e
    have q : base g j b = start g := by unfold base; rw [e]
    change Square.Close _ (R (g.B (lo j b)*v j b) (start g)) _
    rw [e,show g.B 0 = 1 from rfl,one_mul,← q]
    exact hv _ _
  intro x hx j b e
  let m := index j b
  have s := shift r x m hx
  rw [show move m = lo j b from move_index j b e] at s
  have a := s.right (v j b)
  rw [Matrix.smul_mul,L,Matrix.mul_assoc (g.u x m).val] at a
  have t := ((hv j b).left (g.u x m)).pm (phase x m)
  rw [Matrix.mul_smul,smul_comm (pm _) factor] at t
  change Square.Close _ (R (g.B (lo j b)*v j b) (start g)) _
  rw [Square.R_mul]
  exact a.trans t

#print axioms route
end
end MIPStar.Connes.Phase3Wing.Ray
