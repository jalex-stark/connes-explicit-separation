module

public import Connes.SixGap.Compare
public import Connes.SixPush
public import Connes.CrownReach

@[expose] public section
/-! Relative smoothing on six independent roots. The channel depends
on a,b,c,r,t only. In particular it is independent of the marked lamp. -/
namespace MIPStar.Connes.Weighted.Six

open ThomGame.Analysis Crown SixGap
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d n : ℕ} {s : ℝ} (B : Six d)

def half (n : ℕ) (X : CMatrix d) := rotateMap B.r (heat B.shears n X)

/-- The three maps, in order of application from right to left. -/
def channel (n : ℕ) : CMatrix d →CP CMatrix d :=
  applyAfter (matrixMarkovPowerCP B.powers n)
    (applyAfter (rotateCP B.r) (matrixMarkovPowerCP B.shears n))

theorem channel_eq (n : ℕ) (X : CMatrix d) : B.channel n X = heat B.powers n (B.half n X) :=
  rfl

theorem channel_trace [NeZero d] (n : ℕ) (X : CMatrix d) :
    normalizedTrace (B.channel n X) = normalizedTrace X := by
  rw [channel_eq,heat,matrixLazyMarkov_pow_trace,half,rotate_trace,
    heat,matrixLazyMarkov_pow_trace]

theorem channel_one [NeZero d] (n : ℕ) : B.channel n 1 = 1 := by
  have t : rotateMap B.r 1 = 1 := by
    rw [rotate_eq]
    simp only [act,matrixUnitaryConjugation_one]
    module
  simp only [channel_eq,half,heat,matrixLazyMarkov_pow_one,t]

theorem start (X : CMatrix d) : B.Small X (6*Real.sqrt (cost B.G X)) := by
  have t (i : Fin 9) := disp_le_sqrt B.G X i (k := 6) (by norm_num) (by norm_num)
  intro i
  fin_cases i
  · exact t 0
  · exact t 1
  · exact t 2
  · exact t 3
  · exact t 4

theorem extend {X : CMatrix d} (h : B.Small X s) (k : Other B X s) :
    ∀ i, disp (B.G i) X ≤ s := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact k.1
  · exact k.2.1
  · exact k.2.2.1
  · exact k.2.2.2

/-- Pointwise relative contraction with the same constants as the
four-letter theorem, tested only on the compressor tuple. -/
theorem step [NeZero d] (X : CMatrix d) (hs : 0 ≤ s) (hn : n ≤ 2^26)
    (m : hsNorm (X-B.half n X) ≤ 976*Real.sqrt (cost B.G X)+s)
    (f : hsNorm (X-B.channel n X) ≤ 976*Real.sqrt (cost B.G X)+2*s)
    (a : B.Small (B.channel n X) (20*s)) (o : Other B (B.half n X) (9*s))
    (b : ∀ i, B.Small (act (B.G i)⁻¹ (B.channel n X)) (512*s)) :
    Real.sqrt (cost B.G (B.channel n X)) ≤ Real.sqrt (cost B.G X)/256+2^86*s := by
  let r := Real.sqrt (cost B.G X)/256+2^86*s
  have p := Real.sqrt_nonneg (cost B.G X)
  have t (i : Fin 9) (h : disp (B.G i) (B.half n X) ≤ 9*s) :
      disp (B.G i) (B.channel n X) ≤ r :=
    relative_one (L := B.H) (U := B.powers) (powers_le B) hn hs p (B.channel_eq n X)
      (B.start X) (m.trans (by linarith only [hs,p])) (f.trans (by linarith only [p]))
      h a (b i)
  have j : 20*s ≤ r := by unfold r; linarith only [hs,p]
  have q : Other B (B.channel n X) r :=
    ⟨t 5 o.1,t 6 o.2.1,t 7 o.2.2.1,t 8 o.2.2.2⟩
  exact (cost_sup _ _ (B.extend (a.mono j) q)).trans (by unfold r; linarith only [hs,p])

#print axioms step

end
end MIPStar.Connes.Weighted.Six
