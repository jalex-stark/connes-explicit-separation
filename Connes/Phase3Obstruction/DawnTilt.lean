import Connes.Phase3Obstruction.DawnPanel

/-! Tighten the tilt in SkewForm. For the three fixed/moving pairs
on each of the two fixed lamps use coefficients 830/1000 and 690/1000. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn
open Crown Crown.Grid
open Skew (dot_pq form_lower common centered)
set_option maxHeartbeats 840000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem tilted {b : Form E} {P Q Z : E → E} (p : b.Projection P) (q : b.Projection Q)
    (z : b.Projection Z) (x : E)
    (hid : Q (P (Q x)) = (1/19 : ℝ) • (Q x - Z (Q x))) :
    830/1000 * b.dot x (x-P x) + 690/1000 * b.dot x (x-Q x) ≤
      b.dot (x-P x+(x-Q x)) (x-P x+(x-Q x)) := by
  have h := dot_pq p q x hid
  rw [q.energy] at h
  have k := b.square (27675/100000) (P x) (P (Q x))
  rw [← p.adj (P x) (Q x), p.idem,p.energy] at k
  have a := form_lower p q x (76357/100000) (85488/100000)
  simp only [b.add,b.add',b.sub,b.sub',p.energy,q.energy,b.flip (P x) x,
    b.flip (Q x) x,b.flip (Q x) (P x)]
  linarith only [a,h,k,z.nonneg (Q x),p.nonneg x,q.nonneg x]

theorem grids (b : Form E) (f : Array19 E) :
    let a := (dot3 b).dot f (f-P f)
    let t := (dot3 b).dot f (f-Q f)
    let g := f-P f+(f-Q f)
    830/1000*a + 690/1000*t ≤ (dot3 b).dot g g := by
  have hp : P (Crown.Grid.plain (total f)) = Crown.Grid.plain (total f) := by
    funext i j k
    rw [P_eval]
    exact avg_const _
  have hq : Q (Crown.Grid.plain (total f)) = Crown.Grid.plain (total f) := by
    funext i j k
    rw [Q_eval]
    exact avg_const _
  obtain ⟨r,s⟩ := common b f (P_proj b) hp
  obtain ⟨u,v⟩ := common b f (Q_proj b) hq
  have i := tilted (P_proj b) (Q_proj b) (Z_proj b) _ (centered f)
  rw [r,u,s,v] at i
  exact i

#print axioms grids
end MIPStar.Connes.Phase3Obstruction.Dawn
