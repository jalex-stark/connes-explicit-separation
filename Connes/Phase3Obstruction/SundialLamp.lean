import Connes.Phase3Obstruction.SundialModels

/-! Combine the regular models with the angular estimate at the original gap 1/42. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Crown Crown.Grid AltPort FiveSharp Weighted Accel ConnesSeven Residue Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Dawn (Prefix word chart lineY angle factor flatPrefix)
open Oriented (pairMeanEq pairPrice all)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
variable {d : ℕ} {c : Prefix d} {x y z : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {p : F → F → F → ℝ}

open Ray (Regular)
variable {B : Six d}

theorem lamp [NeZero d] (v : Refined B δ) : Steep.Bound B.powers (320*δ) := by
  have g := v.regular
  let H := B.H
  have ord := g.orders
  intro X hx
  have one (i : Fin 5) : (metric d).dot (loss (H i) X) (loss (H i) X) ≥
      159/160 * (metric d).dot X (loss (H i) X) - 80*δ^2 := by
    have p : disp (H i ^ 19) X ≤ 2*δ := by
      have k := (ord i).disp hx
      have v := disp_pow (H i) 0 X
      rw [pow_zero,Nat.cast_zero,zero_mul] at v
      linarith only [k,v]
    linarith only [Tangent.oneAxis (H i) X,pow_le_pow_left₀ (disp_pos _ _) p 2]
  have a : Crown.Pair (3/8*δ) B.a B.b := ⟨v.na,v.nb⟩
  have u := fiveMean (metric d) X (fun i => loss (B.H i) X) δ
    (fun i => Skew.nonneg _ X) (symmetric g.oa g.ob a hx)
    (fun i j hi hj => mixed (g.orders i) (g.orders j) (models v i j hi hj) hx)
    (fun i j hi hj => Ember.commuting (g.orders i) (g.orders j) (Ember.planar g i j hi hj) hx) one
  rw [metric_self, SixGap.markov_powers, (metric d).scale', hs_scale, cost_dot,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at u
  linarith only [u,sq_nonneg δ]

#print axioms lamp

end
end MIPStar.Connes.Phase3Obstruction.Sundial
