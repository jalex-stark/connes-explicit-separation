module

public import Connes.Accel.Uniform
public import Connes.FiveSharp.Final
public import Connes.ShearSharp.Final

@[expose] public section
/-! The original tuple with a single lamp, including the uniform
ready-channel estimates. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
variable {d n r : ℕ} [NeZero d] {B : Base d} {δ q : ℝ}

theorem base_motion (B : Base d) (Z : CMatrix d) (hn : n ≤ 2^21) (hq : 0 ≤ q)
    (u : Estimate B.powers n q Z) (v : Estimate B.shears n q Z)
    (w : Estimate B.powers n q (B.middle n Z))
    (o : B.Other (B.middle n Z) (9*(16*q)))
    (p : B.Small (B.smooth n Z) (20*(16*q)) →
      ∀ j, B.Small (act (B.G j)⁻¹ (B.smooth n Z)) (512*(16*q))) :
    Motion B.G q Z (B.smooth n Z) := by
  have rot : disp B.r Z ≤ 6*Real.sqrt (cost B.G Z) :=
    disp_le_sqrt B.G Z 5 (k:=6) (by norm_num) (by norm_num)
  apply combine hn hq u v w rfl (B.smooth_eq n Z) (B.spare Z) rot B.powers_le B.powers_single _ p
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

omit [NeZero d] in
theorem Estimate.shear_disp {U : Fin 6 → UnitaryMatrix d} {X : CMatrix d}
    (h : Estimate U n q X) (i : Fin 6) : disp (U i) (heat U n X) ≤ 5*(16*q) :=
  (disp_le_sqrt U _ i (k:=5) (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left h.root (by norm_num))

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

omit [NeZero d] in
theorem uniform_shear {U : Fin 6 → UnitaryMatrix d} (g : RootSOS.UnsignedLaws U (512*δ))
    (hδ : 0 ≤ δ) (hd : 2^19*δ ≤ q) : Global U q := by
  apply Global.of_weak (ShearSharp.shear_weak_gap _ (by positivity) g) (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hd]) _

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
