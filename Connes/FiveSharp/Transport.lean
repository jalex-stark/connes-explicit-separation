module

public import Connes.FiveSharp.Shift

@[expose] public section
/-!
# Quadratic transport of the residual inequalities

Both matrix and array calculations use the same normalized-trace pairing.
The approximate order and commutator hypotheses enter only through the
pointwise estimates for the existing Heisenberg lift.
-/

namespace MIPStar.Connes.FiveSharp

open Crown Crown.Grid ThomGame.Analysis
noncomputable section

theorem pair_transfer {e a b s t l r : ℝ} (ha : Link e a s) (hb : Link e b t)
    (hL : Link (2 * e) l r) (h : 49 / 64 * (s + t) ≤ r) :
    49 / 64 * (a + b) ≤ factor ^ 2 * l + 6 * 4097 * e ^ 2 := by
  unfold Link factor at ha hb hL
  unfold factor
  linarith only [ha.1, hb.1, hL.2, h, sq_nonneg e]

theorem diagonal_transfer {e a s l r : ℝ} (ha : Link e a s)
    (hL : Link e l r) (h : r = s) :
    l ≤ factor ^ 2 * a + 3 * 4097 * e ^ 2 := by
  unfold Link factor at ha hL
  unfold factor
  linarith only [ha.2, hL.1, h, sq_nonneg e]

variable {d : ℕ} {x y : UnitaryMatrix d} {e : ℝ} {X : CMatrix d}

theorem first_line (p : Shift e x y X) :
    Link e ((metric d).dot X (loss x X))
      ((dot3 (metric d)).dot (lift19 x y X) (lift19 x y X - P (lift19 x y X))) := by
  apply link_grid
  intro i j k
  simp only [Pi.sub_apply]
  rw [← P_shift]
  exact link_line (X := X) (e := e) x (section19 x y i j k)
    (fun n => section19 x y (i+n) j (k-n*j))
    (fun n => (p.powers n i j k).1)

theorem second_line (p : Shift e x y X) :
    Link e ((metric d).dot X (loss y X))
      ((dot3 (metric d)).dot (lift19 x y X) (lift19 x y X - Q (lift19 x y X))) := by
  apply link_grid
  intro i j k
  simp only [Pi.sub_apply]
  rw [← Q_shift]
  exact link_line (X := X) (e := e) y (section19 x y i j k)
    (fun n => section19 x y i (j+n) k)
    (fun n => (p.powers n i j k).2)

theorem pair_bound (p : Shift e x y X) :
    49 / 64 * (metric d).dot X (loss x X + loss y X) ≤
      factor ^ 2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
      6 * 4097 * e ^ 2 := by
  have hL := link_lift_sq x y p.both
  have hgrid := array_gap (metric d) (lift19 x y X)
  rw [(dot3 (metric d)).add'] at hgrid
  rw [(metric d).add' X]
  exact pair_transfer (first_line p) (second_line p) hL hgrid

theorem diagonal_bound (p : Shift e x y X) :
    (metric d).dot (loss x X) (loss x X) ≤
      factor ^ 2 * (metric d).dot X (loss x X) + 3 * 4097 * e ^ 2 :=
  diagonal_transfer (first_line p) (link_lift_sq x y p.residual_x)
    ((P_proj (metric d)).residual (lift19 x y X))

end
end MIPStar.Connes.FiveSharp
