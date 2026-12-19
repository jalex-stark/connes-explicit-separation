import Connes.Phase3Obstruction.FlintFlatMean

/-! Adjust the free square in SkewForm and SkewGrid to charge
more to the small central part for the three commuting pairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open Crown Crown.Grid Skew
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {b : Form E}
    {P Q Z : E → E} (p : b.Projection P) (q : b.Projection Q)
    (z : b.Projection Z) (x : E)
    (hid : Q (P (Q x)) = (1/19 : ℝ) • (Q x - Z (Q x)))

include p q hid in
theorem flat :
    999/1000 * b.dot x (x-P x) + 999/1000 * b.dot x (x-Q x) ≤
      b.dot (x-P x+(x-Q x)) (x-P x+(x-Q x)) +
        54 * (b.dot (Q x) (Q x) - b.dot (Q x) (Z (Q x))) := by
  have k := b.square (1/1010) (P x) (P (Q x))
  rw [← p.adj (P x) (Q x), p.idem,p.energy] at k
  have h := dot_pq p q x hid
  simp only [b.add,b.add',b.sub,b.sub',p.energy,q.energy,b.flip (P x) x,
    b.flip (Q x) x,b.flip (Q x) (P x)]
  rw [q.energy] at h
  linarith only [form_lower p q x 1 1,h,k,b.pos (P (Q x)),p.nonneg x,q.nonneg x]

end
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Form E) (f : Array19 E)

theorem grids :
    let a := (dot3 b).dot f (f-P f)
    let t := (dot3 b).dot f (f-Q f)
    let g := f-P f+(f-Q f)
    let w := Q f - Z (Q f)
    (5/6*a + 2/3*t ≤ (dot3 b).dot g g) ∧
    (999/1000*a + 999/1000*t ≤ (dot3 b).dot g g + 54*(dot3 b).dot w w) := by
  have hp : P (Crown.Grid.plain (total f)) = Crown.Grid.plain (total f) := by
    funext i j k
    rw [P_eval]
    exact avg_const _
  have hq : Q (Crown.Grid.plain (total f)) = Crown.Grid.plain (total f) := by
    funext i j k
    rw [Q_eval]
    exact avg_const _
  have hz : Z (Crown.Grid.plain (total f)) = Crown.Grid.plain (total f) := by
    funext i j k
    rw [Z_eval]
    exact avg_const _
  obtain ⟨r,s⟩ := common b f (P_proj b) hp
  obtain ⟨u,v⟩ := common b f (Q_proj b) hq
  have i := tilted (P_proj b) (Q_proj b) (Z_proj b) _ (centered f)
  have j := flat (P_proj b) (Q_proj b) _ (centered f)
  rw [r,u,s,v] at i j
  rw [← Form.sub',← (Z_proj b).residual,(Q_proj b).diff,hq,(Z_proj b).diff,hz,
    sub_sub_sub_cancel_right] at j
  exact ⟨i,j⟩

#print axioms grids
end MIPStar.Connes.Phase3Obstruction.Flint
