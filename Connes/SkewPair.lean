module

public import Connes.SkewMeasure

@[expose] public section
/-! SKEW §4. Preserve the two unequal costs when passing from
the array inequalities to the physical measurements. -/
namespace MIPStar.Connes.Skew
open Crown Grid ThomGame.Analysis

variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}
    (p : Chart (2252*δ) (740*δ) a b x y X)

noncomputable def off (a b : UnitaryMatrix d) (X : CMatrix d) :=
  Q (lift19 a b X) - Z (Q (lift19 a b X))

include p

theorem first_line :
    Link (2252*δ) ((metric d).dot X (loss x X))
      ((dot3 (metric d)).dot (lift19 a b X) (lift19 a b X - P (lift19 a b X))) := by
  apply link_grid
  intro i j k
  simp only [Pi.sub_apply]
  rw [← P_shift]
  exact link_line (X:=X) x (section19 a b i j k)
    (fun n => section19 a b (i+n) j (k-n*j)) (fun n => (p.powers n i j k).1)

theorem second_line :
    Link (740*δ) ((metric d).dot X (loss y X))
      ((dot3 (metric d)).dot (lift19 a b X) (lift19 a b X - Q (lift19 a b X))) := by
  apply link_grid
  intro i j k
  simp only [Pi.sub_apply]
  rw [← Q_shift]
  exact link_line (X:=X) y (section19 a b i j k)
    (fun n => section19 a b i (j+n) k) (fun n => (p.powers n i j k).2)

theorem pair :
    let A := (metric d).dot X (loss x X)
    let B := (metric d).dot X (loss y X)
    let L := (metric d).dot (loss x X + loss y X) (loss x X + loss y X)
    let W := (dot3 (metric d)).dot (off a b X) (off a b X)
    (5/6*A + 2/3*B ≤ (33/32)^2 * L + 510000000*δ^2) ∧
    (63/64*A + 63/64*B ≤ (33/32)^2 * L + 510000000*δ^2 + 5*W) := by
  have l := (first_line p).1
  have r := (second_line p).1
  have w := (link_lift_sq a b p.both).2
  unfold factor at l r w
  obtain ⟨u,v⟩ := grids (metric d) (lift19 a b X)
  dsimp only [off]
  constructor
  · linarith only [l,r,w,u,sq_nonneg δ]
  · have h := (dot3 (metric d)).pos (off a b X)
    unfold off at h
    linarith only [l,r,w,v,h,sq_nonneg δ]

#print axioms pair
end MIPStar.Connes.Skew
