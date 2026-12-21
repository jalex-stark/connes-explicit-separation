import Connes.Phase3Wing.LanternTurn
import Deprecated.Connes.Phase3Wing.LanternPrepare

/-! Declarations formerly in `Connes.Phase3Wing.LanternTurn` that no main theorem uses. -/

/-! The right translation has two lifts. Row zero fixes the seed, so
Bob's column identity passes from row one to row two at the local price. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small
open Win (sign gray)
open Wide (lo hi)
open Nine (factor times)
open Phase3Small.Flow (base target)
open Phase3Small.Shift (start cell)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

theorem moves (ok : Fine r) : Nonempty (Moves r p) := by
  have w (x : J) (a : I) : ∃ u : U d, (x=0 → u = g.F (gray a)) ∧
      (x ≠ 0 → Square.Close (aliceFee r p) (u.val * start g) ((2:ℂ) • (target g x a * start g))) := by
    by_cases h : x=0
    · exact ⟨_,fun _ => rfl,fun q => False.elim (q h)⟩
    obtain ⟨u,t⟩ := alice r p x a h
    exact ⟨u,fun q => False.elim (h q),fun _ => t⟩
  choose u hu using w
  choose v hv using prepare ok
  refine ⟨⟨u,fun j b => g.B (lo j b) * v j b,
    fun a => (hu 0 a).1 rfl,fun x h a => (hu x a).2 h,?_,?_⟩⟩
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

#print axioms moves
end
end MIPStar.Connes.Phase3Wing.Lantern
