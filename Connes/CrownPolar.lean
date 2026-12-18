module

public import Connes.CrownDirichlet

@[expose] public section
/-! Relative smoothing. Use the displacement of the initial vector to
center the pairing at both ends of a one-sided action. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
noncomputable section
variable {d h : ℕ}

theorem disp_sub (x : UnitaryMatrix d) (X Y : CMatrix d) :
    disp x (X-Y) ≤ disp x X + disp x Y := by
  rw [disp,map_sub,sub_sub_sub_comm]
  exact (triangle _ 0 _).trans (by rw [sub_zero,zero_sub,hsNorm_neg]; exact le_rfl)

theorem disp_move (x : UnitaryMatrix d) (X Y : CMatrix d) :
    disp x Y ≤ disp x X + 2 * hsNorm (X-Y) := by
  apply (triangle _ (act x X) _).trans
  rw [← map_sub,act_norm,hsNorm_sub_comm Y X]
  linarith only [triangle (act x X) X Y,show hsNorm (act x X-X) = disp x X by rfl]

variable [NeZero d] [NeZero h]

omit [NeZero d] in
private theorem act_sq (x : UnitaryMatrix d) (X : CMatrix d) :
    disp x X ^ 2 = 2*((metric d).dot X X - (metric d).dot (act x X) X) := by
  rw [disp,← metric_self,(metric d).sub,(metric d).sub',(metric d).sub',act_dot,
    (metric d).flip X (act x X)]
  ring

/-- Relative replacement for CrownClosest.near_fixed. The two energies
in the last term concern the initial vector and a signed difference.
This bound needs no operator or Hilbert–Schmidt normalization of X. -/
theorem near_relative (U : Fin h → UnitaryMatrix d) (n : ℕ) (x : UnitaryMatrix d)
    (X : CMatrix d) :
    let Y := heat U n X
    disp x Y ^ 2 ≤ disp x X ^ 2 + 2 * disp x X * hsNorm (X-Y) +
      n * (cost U X / 2^90 + 2^90 * cost U (act x⁻¹ Y-Y)) := by
  let Y := heat U n X
  let Q := act x⁻¹ Y
  have l := heat_cross U n X (Q-Y)
  have m := dot_cs (act x X-X) (X-Y)
  rw [(metric d).sub,(metric d).sub',(metric d).sub'] at l m
  change disp x Y ^ 2 ≤ disp x X ^ 2 + 2 * disp x X * hsNorm (X-Y) +
    n * (cost U X / 2^90 + 2^90 * cost U (Q-Y))
  rw [act_sq,act_sq]
  rw [act_adj x Y Y]
  rw [act_adj x X Y] at m
  change _ ≤ disp x X * hsNorm (X-Y) at m
  change 2 * (((metric d).dot X Q - (metric d).dot X Y) -
    ((metric d).dot Y Q - (metric d).dot Y Y)) ≤ _ at l
  linarith only [l,m]

#print axioms near_relative

end
end MIPStar.Connes.Crown
