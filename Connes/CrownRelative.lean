module

public import Connes.CrownSpare

@[expose] public section
/-! Relative smoothing of the original tuple. The five generator costs
are tested once in each of the two positions of the heat step. -/
namespace MIPStar.Connes.Crown.Base

open ThomGame.Analysis
noncomputable section
variable {d n : ℕ} [NeZero d] {s : ℝ}

omit [NeZero d] in
theorem small_start (B : Base d) (X : CMatrix d) :
    B.Small X (6 * Real.sqrt (cost B.G X)) := by
  have h (i : Fin 9) := disp_le_sqrt B.G X i (k := 6) (by norm_num) (by norm_num)
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4

theorem relative (B : Base d) (X : CMatrix d) (hs : 0 ≤ s) (hn : n ≤ 2^26)
    (f : hsNorm (X-B.smooth n X) ≤ 1024*Real.sqrt (cost B.G X)+2*s)
    (m : hsNorm (X-B.middle n X) ≤ 1024*Real.sqrt (cost B.G X)+2*s)
    (a : B.Small (B.smooth n X) (20*s)) (o : B.Other (B.middle n X) (9*s))
    (b : ∀ i, B.Small (act (B.G i)⁻¹ (B.smooth n X)) (512*s)) :
    Real.sqrt (cost B.G (B.smooth n X)) ≤ Real.sqrt (cost B.G X)/256+2^86*s := by
  let r := Real.sqrt (cost B.G X)/256+2^86*s
  have p := Real.sqrt_nonneg (cost B.G X)
  have t (i : Fin 9) (h : disp (B.G i) (B.middle n X) ≤ 9*s) :
      disp (B.G i) (B.smooth n X) ≤ r :=
    relative_one (L := B.H) (U := B.powers) B.powers_le hn hs p (B.smooth_eq n X)
      (B.small_start X) m f h a (b i)
  have j : 20*s ≤ r := by unfold r; linarith only [hs,p]
  have q : B.Other (B.smooth n X) r :=
    ⟨t 5 o.1,t 6 o.2.1,t 7 o.2.2.1,t 8 o.2.2.2⟩
  exact (cost_sup _ _ (small_all (a.mono j) q)).trans (by unfold r; linarith only [hs,p])

/-- Pointwise version for a trajectory or a spectral cut, with all local
assumptions explicit. There is no operator-norm bound on X in this lemma. -/
theorem relative_of_heat (B : Base d) (X : CMatrix d) {s : ℝ} (hs : 0 ≤ s)
    {n : ℕ} (hn : n ≤ 2^26) (hT : AtHeat B.shears n s X) (hX : AtHeat B.powers n s X)
    (hH : AtHeat B.powers n s (B.middle n X))
    (hO : B.Other (B.middle n X) (9*s))
    (hP : B.Small (B.smooth n X) (20*s) →
      ∀ i, B.Small (act (B.G i)⁻¹ (B.smooth n X)) (512*s)) :
    hsNorm (X-B.smooth n X) ≤ 1024*Real.sqrt (cost B.G X)+2*s ∧
      Real.sqrt (cost B.G (B.smooth n X)) ≤ Real.sqrt (cost B.G X)/256+2^86*s := by
  have a : B.Small (B.smooth n X) (20*s) :=
    initial_bound (L := B.H) (U := B.powers) B.powers_single hH
  have k := step_dists B.powers B.shears B.r X (B.spare X) hX hT
  have f : hsNorm (X-B.smooth n X) ≤ 1024*Real.sqrt (cost B.G X)+2*s :=
    k.2.trans (by linarith only [Real.sqrt_nonneg (cost B.G X)])
  exact ⟨f, B.relative X hs hn f
    (k.1.trans (by linarith only [hs, Real.sqrt_nonneg (cost B.G X)])) a hO (hP a)⟩

#print axioms relative
#print axioms relative_of_heat

end
end MIPStar.Connes.Crown.Base
