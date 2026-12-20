import Connes.GapFormal.Midpoint
import Connes.GapFormal.TrialBound
import Connes.GapFormal.TiltRate
import Connes.GapFormal.SlopeSecantD
import Connes.GapFormal.SlopeSecantE

/-! Dinur/paper/costdirect.tex eq:separate and costweighted.tex eq:tilt.
Price the mixed law, pure lines, last claims, prefix and cross separately. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1400000

namespace W
/-- Correlation bound for the line test (eq:separate). -/
def s₀ : ℝ := 17/262144
/-- Correlation bound for the mixed law (eq:separate). -/
def s₁ : ℝ := 11889/12500000
/-- Root probability allowance for the full transcript comparison (eq:separate). -/
def rootError : ℝ := 56/262144
/-- Collision probability allowance for the hash (eq:separate). -/
def collision : ℝ := 1/256
/-- Small cutoff used to absorb the last-claim feedback (eq:separate). -/
def cutoff : ℝ := 449032357281/4000000000000000
/-- Price allowance for the short prefix test (eq:separate). -/
def prefixFee : ℝ := 1058733/12500000
end W

/-- Inputs to a scalar support bound on a single side (eq:separate). -/
structure Support (x T : ℝ) : Prop where
  pos : 1 < x*T
  funds : Charge 1 (1/(x*T-1)) T

/-- The multipliers and exact entropy charges for a tariff (eq:separate). -/
structure Fees (t : Tariff) where
  td : ℝ
  kd : ℝ
  sd : ℝ
  tp : ℝ
  sp : ℝ
  TP : ℝ
  g : ℝ
  TA : ℝ
  TK : ℝ
  shiftD : Shift td W.s₁ sd
  shiftP : Shift tp W.s₀ sp
  disp : Scalar td kd t.c
  kdPos : 0 ≤ kd
  line : 3/2 ≤ tp
  mixed : Charge (tiltedH td kd t.c W.s₁ sd) (td-kd) t.T
  pure : Charge (tiltedH tp (mid tp) 0 W.s₀ sp) (tp-mid tp) TP
  last : Support g TA
  short : Support t.k TK
  cross : Support (t.k/2) (2*t.TB)
  loss : 1+1/(td-1) ≤ t.T*t.k
  fee : 1 ≤ t.T ∧ 628/1000 ≤ t.TB ∧ t.k ≤ 2

namespace Fees
variable {t : Tariff} (f : Fees t)

/-- The seven image charges are selected once, before the refinements (eq:separate). -/
def price : Fin 7 → Penalty :=
  ![separationPrice,Penalty.projected,f.mixed.node,f.pure.node,
    f.last.funds.node,f.short.funds.node,f.cross.funds.node]

/-- The simultaneous charge family includes the separation price (eq:separate). -/
lemma sep : separationPrice ∈ Set.range f.price := ⟨0,rfl⟩
/-- The simultaneous charge family includes the individual image price (eq:separate). -/
lemma half : Penalty.projected ∈ Set.range f.price := ⟨1,rfl⟩

/-- Pay for the mixed law with the displaced center rate (eq:separate). -/
theorem mixture : Sharp f.price f.td f.kd t.c W.s₁ f.sd t.T :=
  ⟨f.shiftD,f.kdPos,t.pos.2.1,f.disp,f.mixed.funds ⟨2,rfl⟩⟩

/-- Pay for pure lines using the midpoint rate (eq:separate). -/
theorem lines : Sharp f.price f.tp (mid f.tp) 0 W.s₀ f.sp f.TP :=
  ⟨f.shiftP,zero_le_one.trans (mid_one f.line),le_rfl,midpoint f.line,
    f.pure.funds ⟨3,rfl⟩⟩

/-- Cover the last claim with its dual image price (eq:separate). -/
theorem last_cost : Funds f.price 1 (1/(f.g*f.TA-1)) f.TA :=
  f.last.funds.funds ⟨4,rfl⟩

/-- Cover the prefix test with its dual image price (eq:separate). -/
theorem prefix_cost : Funds f.price 1 (1/(t.k*f.TK-1)) f.TK :=
  f.short.funds.funds ⟨5,rfl⟩

/-- Cover the cross test at twice the per-side charge (eq:separate). -/
theorem cross_cost : Funds f.price 1 (1/(t.k*t.TB-1)) (2*t.TB) := by
  rw [show t.k*t.TB = t.k/2*(2*t.TB) by ring]
  exact f.cross.funds.funds ⟨6,rfl⟩

end Fees
#print axioms Fees.mixture
#print axioms Fees.lines
#print axioms Fees.prefix_cost
#print axioms Fees.cross_cost
end MIPStar.GapFormal.ScalePrice
