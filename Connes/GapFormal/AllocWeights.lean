import Connes.GapFormal.TwoBudgets
import Connes.GapFormal.MeasuredCost

/-! Dinur/paper/costterminal.tex, eq:checkprice. Reciprocal weights for
the ordinary sums in the two endpoint estimates. Values use exact rationals. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Allocation
open Moving Real
set_option maxHeartbeats 1700000

/-- Lower bound on the probability that incorrect records have different sums (eq:checkprice). -/
def detect : ℝ := 1-2/262144

/-- Upper bounds for the scalar coefficients in eq:changes and eq:transcript. -/
def cutoff : ℝ := 73/100
/-- Rational ceiling for the active part of the transcript change (eq:checkprice). -/
def active : ℝ := 4317871242101/40000000000000000
/-- Feedback coefficient used with the raised mixture and motion estimates (eq:checkprice). -/
def feedback : ℝ := 1079584349/10000000000000
/-- Multiplier of the square root of the raised line loss (eq:checkprice). -/
def linePrice : ℝ := 5081218385547/2500000000000
/-- Multiplier of the line displacement in the last claim (eq:checkprice). -/
def lineChange : ℝ := 176790190101/125000000000
/-- Multiplier of the full prompt displacement in prefix consistency (eq:checkprice). -/
def fullChange : ℝ := 5353591152153/5000000000000
/-- Common conversion factor from the terminal errors to the initial error (eq:checkprice). -/
def factor : ℝ := 10767141015017/10000000000000

/-- Parameters independent of the slope of the supporting line (eq:checkprice). -/
structure Weights where
  tariff : Tariff
  layout : Layout
  P : ℝ
  B : ℝ
  θ : Bool → ℝ
  θv : ℝ

/-- Beam allocation with a separate measured allowance per endpoint (eq:checkprice). -/
def beam : Weights where
  tariff := beamRates
  layout := beamLayout
  P := 253165763/19984551
  B := 918089983/99922755
  θ z := if z then 905878178459/2000000000000 else 4530131334161/10000000000000
  θv := 3591277904209/10000000000000

/-- Lumen allocation with a separate measured allowance per endpoint (eq:checkprice). -/
def lumen : Weights where
  tariff := lumenRates
  layout := lumenLayout
  P := 1251145293/99913846
  B := 1045141867/99913846
  θ z := if z then 563164502963/1250000000000 else 456563737019/1000000000000
  θv := 1794319163/5000000000

namespace Weights
variable (w : Weights) (z : Bool)

/-- Squared price for the P contribution across the two orientations (eq:checkprice). -/
def wp := 2*w.P^2
/-- Squared price for the J contribution across the two orientations (eq:checkprice). -/
def wj := 2*w.B^2
/-- Induced price for I after balancing against P (eq:checkprice). -/
def wi := w.wj^2/(4*w.wp)
/-- Share of the combined motion price assigned to the line (eq:checkprice). -/
def u := w.wp/(w.wp+w.wj/2)
/-- Uniform multiplier from the largest displacement coefficient (eq:checkprice). -/
def M := 1+w.layout.cmax
/-- Measured P weight in units of one hundred million (eq:checkprice). -/
def ap : ℝ := (w.tariff.measured z).P/100000000
/-- Measured J weight in units of one hundred million (eq:checkprice). -/
def aj : ℝ := (w.tariff.measured z).J/100000000
/-- Measured I weight in units of one hundred million (eq:checkprice). -/
def ai : ℝ := (w.tariff.measured z).I/100000000
/-- Measured A weight in units of one hundred million (eq:checkprice). -/
def aa : ℝ := (w.tariff.measured z).A/100000000
/-- Measured C weight in units of one hundred million (eq:checkprice). -/
def ac : ℝ := (w.tariff.measured z).C/100000000
/-- Scaled cross-test weight (eq:checkprice). -/
def ab : ℝ := w.tariff.cross/100000000
/-- Scaled independent line weight (eq:checkprice). -/
def vl : ℝ := w.tariff.line/100000000
/-- Scaled independent batch weight (eq:checkprice). -/
def vb : ℝ := w.tariff.batch/100000000
/-- Scaled independent full-prompt weight (eq:checkprice). -/
def vf : ℝ := w.tariff.full/100000000
/-- Common surplus fraction allowed by both J and I prices (eq:checkprice). -/
def share := min (w.aj z/w.wj) (w.ai z/w.wi)-1
/-- Residual P allowance after paying the common surplus (eq:checkprice). -/
def remaining := w.ap z-(1+w.share z)*w.wp
/-- Fraction of extra motion affordable from the batch weight (eq:checkprice). -/
def extra := w.vb/(w.M*(1-w.u))-1
/-- Line weight left after the joint motion allocation (eq:checkprice). -/
def rest := w.vl-(1+w.extra)*w.M*w.u
/-- Detection allowance left for the cross comparison (eq:checkprice). -/
def crossShare := detect-2*w.θv
/-- Full-prompt coefficient charged to the prefix motion (eq:checkprice). -/
def fullShare := (factor*fullChange)^2/w.θv

/-- A type's contribution to the inverse sum in eq:checkprice. -/
structure CheckedAt : Prop where
  p : 0 < w.ap z
  a : 0 < w.aa z
  c : 0 < w.ac z
  o : 0 < w.share z
  y : 0 < w.remaining z
  h : 0 < w.θ z
  j : (1+w.share z)*w.wj ≤ w.aj z
  i : (1+w.share z)*w.wi ≤ w.ai z
  portion : w.ap z - w.wp ≤ w.layout.frac*w.ap z
  last : factor^2*(linePrice^2/w.remaining z+feedback^2/w.share z+1/w.aa z) ≤ w.θ z
  prefixPrice : factor^2*(19*w.layout.bc) ≤ w.θ z*w.ac z

/-- The measured and variation certificates share their physical test weights (eq:checkprice). -/
structure Checked : Prop where
  pp : 0 < w.P
  pb : 0 < w.B
  uBounds : 0 ≤ w.u ∧ w.u ≤ 1
  m : 0 < w.M
  bc : 0 < w.layout.bc
  frac : 0 ≤ w.layout.frac
  both : ∀ z, w.CheckedAt z
  cr : 0 < w.ab
  inv : w.θ false + w.θ true + 1/w.ab ≤ detect
  extraPos : 0 < w.extra
  restPos : 0 < w.rest
  splitPos : 0 < w.θv
  crossPos : 0 < w.crossShare
  vLine : factor^2*(lineChange^2/w.rest+feedback^2/w.extra) ≤ w.θv
  vBatch : (1+w.extra)*w.M*(1-w.u) ≤ w.vb
  vFull : w.fullShare + 1/(2*w.crossShare) ≤ w.vf

end Weights

open Weights
/-- Verify the Beam allocation at each auxiliary parameter (eq:checkprice). -/
private theorem beam_at (z : Bool) : beam.CheckedAt z := by
  cases z <;> constructor <;> norm_num [beam,remaining,share,ap,aj,ai,aa,ac,wp,wj,wi,
    factor,linePrice,feedback,beamRates,beamLayout,min_def]

/-- Verify the Lumen allocation at each auxiliary parameter (eq:checkprice). -/
private theorem lumen_at (z : Bool) : lumen.CheckedAt z := by
  cases z <;> constructor <;> norm_num [lumen,remaining,share,ap,aj,ai,aa,ac,wp,wj,wi,
    factor,linePrice,feedback,lumenRates,lumenLayout,min_def]

/-- Both reciprocal tests for the ten-bit square row (eq:checkprice). -/
theorem beam_checked : beam.Checked := by
  constructor
  all_goals first | exact beam_at | norm_num [beam,rest,extra,ab,vl,vb,vf,crossShare,fullShare,
    detect,factor,feedback,lineChange,fullChange,u,wp,wj,M,beamRates,beamLayout]

/-- Both reciprocal tests for the hashed batch row (eq:checkprice). -/
theorem lumen_checked : lumen.Checked := by
  constructor
  all_goals first | exact lumen_at | norm_num [lumen,rest,extra,ab,vl,vb,vf,crossShare,fullShare,
    detect,factor,feedback,lineChange,fullChange,u,wp,wj,M,lumenRates,lumenLayout]

#print axioms beam_checked
#print axioms lumen_checked
end MIPStar.GapFormal.Signal.Allocation
