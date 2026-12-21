import Deprecated.Connes.Phase3Obstruction.OrientedResidual

/-! Combine the two controls from SkewGrid, keeping distinct constants
for clean centrality pairs and the three commuting pairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Central (Linked linked_cube)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {c : F → F → F → ℝ} {t : F → F → ℝ}

theorem joint (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1) :
    let f := lift19 a b X
    let R := f - P f + (f - Q f)
    let W := loss x X + loss y X
    (dot3 (metric d)).dot R R ≤ Skew.factor * (metric d).dot W W +
      33*(4/3*δ^2*all c + 4*δ^2*all (fun _ => t)) := by
  intro f R W
  let cost := fun (_ j k : F) => 4/3*δ^2*pairPrice c j k +
    4*δ^2*avg (fun n => t k n^2)
  have h (i j k : F) : Linked (cost i j k) ((metric d).dot W W)
      ((metric d).dot (R i j k) (R i j k)) := by
    have u := Skew.link_sq (show hsNorm (lift19 a b W i j k - R i j k) ≤
        hsNorm (lift19 a b W i j k - R i j k) from le_rfl)
    have g := Central.of_link u (bothSq p hx i j k)
    simpa only [lift19,act_dot] using g
  have v := (linked_cube h).2
  have e : Accel.cube cost = 4/3*δ^2*all c + 4*δ^2*all (fun _ => t) := by
    simp only [Accel.cube,cost,avg_add,avg_mul,avg_const,pairMeanEq]
    rw [show all (fun _ => t) = avg (fun k => avg (fun n => t k n^2)) by
      unfold all;rw [avg_const]]
  rwa [e] at v

theorem angle (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1)
    (m : all c ≤ 601000) (n : all (fun _ => t) ≤ 76000) :
    5/6*(metric d).dot X (loss x X) + 2/3*(metric d).dot X (loss y X) ≤
      (33/32)^2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        47000000*δ^2 := by
  have l := (firstLine p hx).1
  have r := (secondLine p hx).1
  have w := joint p hx
  unfold Skew.factor at l r w
  have u := (Skew.grids (metric d) (lift19 a b X)).1
  linarith only [l,r,w,u,sq_nonneg δ,mul_le_mul_of_nonneg_left m (sq_nonneg δ),
    mul_le_mul_of_nonneg_left n (sq_nonneg δ)]

theorem angled (g : Residue.Close δ (2*δ) x y) (hx : matrixOpNorm X ≤ 1) :
    5/6*(metric d).dot X (loss x X) + 2/3*(metric d).dot X (loss y X) ≤
      (33/32)^2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        47000000*δ^2 := by
  obtain ⟨a,b,p,u,v⟩ := g
  rcases p.rel with h|h
  · exact angle (chart p h u v) hx costs.1 costs.2
  · exact angle (commuting p h u v) hx (flatCosts.1.trans (by norm_num))
      (flatCosts.2.trans (by norm_num))

theorem planar (p : Clean δ a b) (h : Near δ (ck a b) 1) (u : Near (2*δ) x a)
    (v : Near (2*δ) y b) (hx : matrixOpNorm X ≤ 1) :
    63/64*(metric d).dot X (loss x X) + 63/64*(metric d).dot X (loss y X) ≤
      (33/32)^2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        19500000*δ^2 := by
  have m := commuting p h u v
  have l := (firstLine m hx).1
  have r := (secondLine m hx).1
  have w := joint m hx
  unfold Skew.factor at l r w
  have q := (Skew.grids (metric d) (lift19 a b X)).2
  have z := Skew.off_bound (δ:=δ/13) (h.mono (by linarith)) hx
  unfold Skew.off at z
  linarith only [l,r,w,q,z,sq_nonneg δ,mul_le_mul_of_nonneg_left flatCosts.1 (sq_nonneg δ),
    mul_le_mul_of_nonneg_left flatCosts.2 (sq_nonneg δ)]

#print axioms angled
#print axioms planar
end
end MIPStar.Connes.Phase3Obstruction.Oriented
