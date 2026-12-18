import scratch.connes.CrownReach
import scratch.connes.FiveSharp.Final
import scratch.connes.ShearSharp.Final

/-! Relative smoothing. All numerical and group hypotheses of the
contraction estimate from FINITE2 §2 are now proved for both tuples. -/
namespace MIPStar.Connes.Crown.Base.Inputs

open AltPort
noncomputable section
variable {d n : ℕ} [NeZero d] {B : Base d} {δ s : ℝ} (g : B.Inputs δ)
include g

/-- One step contracts G-energy in root scale with a linear error. -/
theorem improvement (hn : n ≤ 2^26) (u : Good B.powers n s) (v : Good B.shears n s)
    (hd : δ ≤ s) : Improvement B.G (B.smooth n) s := by
  have p := g.pos
  have hs := p.trans hd
  refine ⟨hs,B.smooth_one n,B.smooth_trace n,?_,?_,?_⟩
  · intro X hx
    rw [smooth_eq]
    exact heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  · intro X hx
    exact (step_dists B.powers B.shears B.r X (B.spare X) (u X hx) (v X hx)).2
  · intro X hx
    have hm : matrixOpNorm (B.middle n X) ≤ 1 := rotate_op _ (heat_op _ _ hx)
    have hq : matrixOpNorm (B.smooth n X) ≤ 1 := heat_op _ _ hm
    have o : B.Other (B.middle n X) (9*s) := by
      obtain ⟨a,b,c,e⟩ := other_heat g v hx
      have k : 5*s + 4*δ ≤ 9*s := by linarith only [hd]
      exact ⟨a.trans k,b.trans k,c.trans k,e.trans k⟩
    refine (B.relative_of_heat X hs hn (v X hx) (u X hx) (u _ hm) o ?_).2
    intro a i
    exact (a.propagate g hq i).mono (by linarith only [hd,hs])

/-- All constants in the two gap-to-algebra steps are now explicit. -/
theorem rapid (hd : δ ≤ tiny 4720) : Ready B.H (tiny 4550) ∧ Ready B.G (tiny 4550) := by
  have p := g.pos
  have a := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2^32)
  have u := rapid_heat B.powers (by norm_num) (by norm_num) (by positivity) a
    (FiveSharp.weak g)
  have l : 2^10*(512*δ) ≤ 2^32*tiny 4720 := by linarith only [p,a]
  have v := rapid_heat B.shears (by norm_num) (by norm_num) (by positivity) l
    (ShearSharp.shear_weak_gap _ (by positivity) g.shear_rows)
  exact ⟨positive_ready B.powers_le B.powers_single u,
    (g.improvement le_rfl u v (hd.trans (tiny_anti (by decide)))).ready⟩

#print axioms improvement
#print axioms rapid

end
end MIPStar.Connes.Crown.Base.Inputs
