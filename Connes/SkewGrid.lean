module

public import Connes.SkewForm

@[expose] public section
/-! SKEW §2. Remove the constant array, and control the extra
term by the squared norm of the nonconstant central part. -/
namespace MIPStar.Connes.Skew

open Crown Grid
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Form E) (f : Array19 E)

theorem centered :
    let h := f - plain (total f)
    Q (P (Q h)) = (1/19 : ℝ) • (Q h - Z (Q h)) := by
  dsimp only
  rw [PQP, zero_center, show plain (0 : E) = 0 from rfl, add_zero]

theorem common {p : Array19 E → Array19 E} (u : (dot3 b).Projection p)
    (hp : p (plain (total f)) = plain (total f)) :
    let h := f - plain (total f)
    h-p h = f-p f ∧ (dot3 b).dot h (f-p f) = (dot3 b).dot f (f-p f) := by
  constructor
  · rw [u.diff,hp,sub_sub_sub_cancel_right]
  · rw [Form.sub,Form.sub' _ (plain _),← u.adj,hp,sub_self,sub_zero]

theorem grids :
    let a := (dot3 b).dot f (f-P f)
    let t := (dot3 b).dot f (f-Q f)
    let g := f-P f+(f-Q f)
    let w := Q f - Z (Q f)
    (5/6*a + 2/3*t ≤ (dot3 b).dot g g) ∧
    (63/64*a + 63/64*t ≤ (dot3 b).dot g g + 4*(dot3 b).dot w w) := by
  have hp : P (plain (total f)) = plain (total f) := by
    funext i j k
    rw [P_eval]
    exact avg_const _
  have hq : Q (plain (total f)) = plain (total f) := by
    funext i j k
    rw [Q_eval]
    exact avg_const _
  have hz : Z (plain (total f)) = plain (total f) := by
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
end MIPStar.Connes.Skew
