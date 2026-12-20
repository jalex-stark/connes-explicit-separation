import Connes.GapFormal.Charge

/-! Dinur/paper/costterminal.tex and Signal/LUMEN.md. Every affine support
uses six simultaneous image prices. The first two are fixed across the rows. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Connes.Dinur Connes.Dinur.Transfer Signal Image Real
set_option maxHeartbeats 1300000

/-- Correlation of two line prompts, excess over the mean (sec:terminal). -/
def lineCorr : ℝ := 18/262144

/-- Leakage probability at a low-degree prefix with a 16-bit check (sec:terminal). -/
def prefixError : ℝ := 65/262144 + 1/65536

/-- The four layout constants shared by every slope of a terminal construction (sec:terminal). -/
structure Layout where
  corr : ℝ
  cmax : ℝ
  frac : ℝ
  bc : ℝ

/-- Fixed constants for the Beam price rows (sec:terminal). -/
def beamLayout : Layout := ⟨9607882709/10000000000000,137/1000,54718958/1000000000,1042/1000⟩
/-- Fixed constants for the Lumen price rows (sec:terminal). -/
def lumenLayout : Layout := ⟨9955676132/10000000000000,138/1000,56809220/1000000000,1055/1000⟩

/-- One price row. The displacement and the two line prices are kept distinct. The prefix
exponent equals h/τ on all nineteen rows (sec:terminal). -/
structure Row (l : Layout) (a : Price) where
  t : ℝ
  k : ℝ
  c : ℝ
  T : ℝ
  TP : ℝ
  C : ℝ
  corrBound : 0 < l.corr ∧ l.corr ≤ 1/32
  tPos : 3/2 ≤ t
  kPos : 0 ≤ k ∧ k ≤ t
  cPos : 0 ≤ c ∧ c ≤ l.cmax
  prices : 0 < a.h ∧ 0 < a.t ∧ 1+1/(t-1) = a.h
  rule : Scalar t k c
  mixed : Charge (H t k c l.corr) (t-k) T
  pure : Charge (H t (mid t) 0 lineCorr) (t-mid t) TP
  transcript : Charge 1 (t-1) a.t
  short : Charge 1 (1/(C*(a.h/a.t)-1)) C
  raised : T ≤ TP ∧ T + l.frac*(TP-T) ≤ a.t
  prefixSlope : 1 < C*(a.h/a.t) ∧ a.h/a.t ≤ 2
  prefixBound : (√(C/a.t) + √(2*prefixError*(1/a.h+1/a.t)))^2 ≤ l.bc

namespace Row
variable {l : Layout} {a : Price} (b : Row l a)

/-- Finite list required in the entropy argument (sec:terminal). -/
def price : Fin 6 → Penalty :=
  ![separationPrice,Penalty.projected,b.mixed.node,b.pure.node,
    b.transcript.node,b.short.node]

/-- Certify the motion rate for the measured mixture (sec:terminal). -/
lemma measured : Rate b.price b.t b.k b.c l.corr b.T :=
  ⟨b.corrBound.1,b.corrBound.2,lt_of_lt_of_le (by norm_num : (1:ℝ) < 3/2) b.tPos,
    b.kPos.1,b.kPos.2,b.cPos.1,b.rule,b.mixed.funds ⟨2,rfl⟩⟩

/-- Certify the midpoint rate for the line component (sec:terminal). -/
lemma lines : Rate b.price b.t (mid b.t) 0 lineCorr b.TP := by
  refine ⟨by norm_num [lineCorr],by norm_num [lineCorr],
    lt_of_lt_of_le (by norm_num : (1:ℝ) < 3/2) b.tPos,zero_le_one.trans (mid_one b.tPos),
    ?_,le_rfl,midpoint b.tPos,b.pure.funds ⟨3,rfl⟩⟩
  exact sub_nonneg.mp b.pure.projected.le

/-- The transcript price pays for direct comparison (sec:terminal). -/
lemma direct : Funds b.price 1 (b.t-1) a.t := b.transcript.funds ⟨4,rfl⟩

/-- The short price pays the prefix comparison with its dual weight (sec:terminal). -/
lemma prefixPrice : Funds b.price 1 (1/(b.C*(a.h/a.t)-1)) b.C := b.short.funds ⟨5,rfl⟩

/-- The common family contains the separation penalty (sec:terminal). -/
lemma separated : separationPrice ∈ Set.range b.price := ⟨0,rfl⟩
/-- The common family contains the individual projected penalty (sec:terminal). -/
lemma half : Penalty.projected ∈ Set.range b.price := ⟨1,rfl⟩

#print axioms measured
#print axioms lines
#print axioms direct
#print axioms prefixPrice
end Row
end MIPStar.GapFormal.Moving
