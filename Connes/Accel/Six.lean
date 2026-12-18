module

public import Connes.Accel.Base
public import Connes.SixChannel

@[expose] public section
/-! The split tuple after corner extraction. This uses the improved
1/200 gap with squared error 2^51 times the squared unsigned tolerance. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown Weighted SixGap
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
variable {d n r : ℕ} [NeZero d] {B : Six d} {δ q : ℝ}

theorem six_motion (B : Six d) (Z : CMatrix d) (hn : n ≤ 2^21) (hq : 0 ≤ q)
    (u : Estimate B.powers n q Z) (v : Estimate B.shears n q Z)
    (w : Estimate B.powers n q (B.half n Z))
    (o : Other B (B.half n Z) (9*(16*q)))
    (p : B.Small (B.channel n Z) (20*(16*q)) →
      ∀ j, B.Small (act (B.G j)⁻¹ (B.channel n Z)) (512*(16*q))) :
    Motion B.G q Z (B.channel n Z) := by
  have rot : disp B.r Z ≤ 6*Real.sqrt (cost B.G Z) :=
    disp_le_sqrt B.G Z 5 (k:=6) (by norm_num) (by norm_num)
  apply combine hn hq u v w rfl (B.channel_eq n Z) (weighted_distance B Z) rot (powers_le B) (powers_single B) _ p
  intro a i
  fin_cases i
  · exact .inl (a 0)
  · exact .inl (a 1)
  · exact .inl (a 2)
  · exact .inl (a 3)
  · exact .inl (a 4)
  · exact .inr o.1
  · exact .inr o.2.1
  · exact .inr o.2.2.1
  · exact .inr o.2.2.2

theorem six_step (g : B.Strong δ) (up : r ≤ 3800)
    (hd : δ ≤ tiny (r+55))
    (u : Global B.powers (tiny (r+55))) (v : Global B.shears (tiny (r+55)))
    (hn : n = 2^21) : Active B.G (B.channel n) (tiny (r+55)) := by
  have hs := tiny_pos (r+55)
  refine ⟨B.channel_one n,B.channel_trace n,?_,?_⟩
  · intro X hx
    rw [Six.channel_eq]
    exact heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  · intro X hx
    have hm : matrixOpNorm (B.half n X) ≤ 1 := rotate_op _ (heat_op _ _ hx)
    have hq : matrixOpNorm (B.channel n X) ≤ 1 := heat_op _ _ hm
    have t := v.estimate up hn hx
    apply six_motion B X hn.le hs.le (u.estimate up hn hx) t (u.estimate up hn hm)
    · obtain ⟨a,b,c,e⟩ := averaged g (heat_op _ _ hx)
        (t.shear_disp 0) (t.shear_disp 3) (t.shear_disp 4)
      have k : 5*(16*tiny (r+55)) + 4*δ ≤ 9*(16*tiny (r+55)) := by linarith only [hd,hs]
      exact ⟨a.trans k,b.trans k,c.trans k,e.trans k⟩
    · intro a i
      exact (a.propagate g hq i).mono (by linarith only [hd,hs])

theorem six_tight (g : B.Strong δ) (up : r ≤ 3800) (hd : δ ≤ tiny (r+81)) :
    Ready B.H (tiny r) ∧ Ready B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^26*δ ≤ tiny (r+55) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+55)) := by
    apply Global.of_weak (SixGap.weak_core g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := uniform_shear (roots g) p
    (show 2^19*δ ≤ tiny (r+55) by linarith only [a,p])
  exact ⟨u.first up (powers_le B) (powers_single B),
    (six_step g up (hd.trans (tiny_anti (by omega))) u v rfl).ready up (tiny_pos _).le le_rfl⟩

theorem six_active (g : B.Strong δ) (up : r ≤ 3800) (hd : δ ≤ tiny (r+90)) :
    Ready B.H (tiny r) ∧ Ready B.G (tiny r) :=
  six_tight g up (hd.trans (tiny_anti (by omega)))

#print axioms six_tight
#print axioms six_active
end MIPStar.Connes.Accel
