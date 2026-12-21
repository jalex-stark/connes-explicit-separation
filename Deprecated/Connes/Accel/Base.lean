import Connes.Accel.Base
import Deprecated.Connes.FiveSharp.Final
import Deprecated.Connes.ShearSharp.Final

/-! Declarations formerly in `Connes.Accel.Base` that no main theorem uses. -/

/-! The original tuple with a single lamp, including the uniform
ready-channel estimates. -/
namespace MIPStar.Connes.Accel
open AltPort Crown
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
variable {d n r : ℕ} [NeZero d] {B : Base d} {δ q : ℝ}

theorem base_step (g : B.Inputs δ) (up : r ≤ 3800)
    (hd : δ ≤ tiny (r+55))
    (u : Global B.powers (tiny (r+55))) (v : Global B.shears (tiny (r+55)))
    (hn : n = 2^21) : Active B.G (B.smooth n) (tiny (r+55)) := by
  have hs := tiny_pos (r+55)
  refine ⟨B.smooth_one n,B.smooth_trace n,?_,?_⟩
  · intro X hx
    rw [Base.smooth_eq]
    exact heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  · intro X hx
    have hm : matrixOpNorm (B.middle n X) ≤ 1 := rotate_op _ (heat_op _ _ hx)
    have hq : matrixOpNorm (B.smooth n X) ≤ 1 := heat_op _ _ hm
    have t := v.estimate up hn hx
    apply base_motion B X hn.le hs.le (u.estimate up hn hx) t (u.estimate up hn hm)
    · obtain ⟨a,b,c,e⟩ := g.averaged (heat_op _ _ hx)
        (t.shear_disp 0) (t.shear_disp 3) (t.shear_disp 4)
      have k : 5*(16*tiny (r+55)) + 4*δ ≤ 9*(16*tiny (r+55)) := by linarith only [hd,hs]
      exact ⟨a.trans k,b.trans k,c.trans k,e.trans k⟩
    · intro a i
      exact (a.propagate g hq i).mono (by linarith only [hd,hs])

theorem base_tight (g : B.Inputs δ) (up : r ≤ 3800) (hd : δ ≤ tiny (r+86)) :
    Ready B.H (tiny r) ∧ Ready B.G (tiny r) := by
  have p := g.pos
  have a : 2^31*δ ≤ tiny (r+55) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+55)) := by
    apply Global.of_weak (FiveSharp.weak_core g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := uniform_shear g.shear_rows p
    (show 2^19*δ ≤ tiny (r+55) by linarith only [a,p])
  exact ⟨u.first up B.powers_le B.powers_single,
    (base_step g up (hd.trans (tiny_anti (by omega))) u v rfl).ready up (tiny_pos _).le le_rfl⟩

theorem base_active (g : B.Inputs δ) (up : r ≤ 3800) (hd : δ ≤ tiny (r+90)) :
    Ready B.H (tiny r) ∧ Ready B.G (tiny r) :=
  base_tight g up (hd.trans (tiny_anti (by omega)))

#print axioms base_tight
#print axioms base_active
end MIPStar.Connes.Accel
