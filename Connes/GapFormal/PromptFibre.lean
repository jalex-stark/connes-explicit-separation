import Connes.GapFormal.PromptCut

/-! costenergy.tex eq:varD. On incident point and line pairs the
two iterated matrix averages have the same total. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Prompt
open Block
variable (T : Point F → Line F → Op ι)

/-- Restrict a point and line array to the parameters of a fixed line (eq:varD). -/
def onLine (w : Line F) (t : F) := T (point c w t) w

/-- Average over incident lines at each point (eq:varD). -/
def pointMean (x : Point F) := mix (through c x).w (T x)
/-- Average over parameters on each line (eq:varD). -/
def lineMean (w : Line F) := mix (Par).w (onLine c T w)
/-- Mean conditional variance along the lines (eq:varD). -/
def lineLoss := (Lns).E fun w => varM (Par) (onLine c T w)
/-- Mean conditional variance at the points (eq:varD). -/
def pointLoss := (Pts).E fun x => varM (through c x) (T x)
/-- Variance of the point means (eq:varD). -/
def change := varM (Pts) (pointMean c T)

/-- The conditional variance along lines is nonnegative (eq:varD). -/
lemma lines_nn : 0 ≤ lineLoss c T := Draw.nn _ fun _ => mpos _ _
/-- The conditional variance at points is nonnegative (eq:varD). -/
lemma points_nn : 0 ≤ pointLoss c T := Draw.nn _ fun _ => mpos _ _
/-- The variance of point means is nonnegative (eq:varD). -/
lemma change_nn : 0 ≤ change c T := mpos _ _

omit [Fintype ι] in
/-- The two orders of incidence averaging give the same matrix (eq:varD). -/
lemma mean_eq :
    mix (Pts).w (pointMean c T) = mix (Lns).w (lineMean c T) := by
  ext i j; apply Complex.ext
  · simp only [pointMean,lineMean,onLine,point,m_re]
    exact through_E c (fun x w => (T x w i j).re)
  · simp only [pointMean,lineMean,onLine,point,m_im]
    exact through_E c (fun x w => (T x w i j).im)

/-- The two conditional variance decompositions give the same total (eq:varD). -/
lemma sums :
    change c T + pointLoss c T = varM (Lns) (lineMean c T) + lineLoss c T := by
  simp only [change,pointLoss,lineLoss,varM,mean_eq,Draw.sub]
  rw [through_E c (fun x w => sqF (T x w))]
  unfold pointMean lineMean onLine point
  abel

/-- Average the line means back over a point's incident lines (eq:varD). -/
def smooth (x : Point F) := mix (through c x).w (lineMean c T)

/-- Bound the discrepancy from the smoothed mean by the variance along lines (eq:varD). -/
lemma discrepancy :
    (Pts).E (fun x => sqF (pointMean c T x-smooth c T x)) ≤ lineLoss c T := by
  have e (x : Point F) := mpos (through c x) (fun w => T x w-lineMean c T w)
  have g := (Pts).mono fun x => sub_nonneg.mp (e x)
  simp only [m_sub] at g
  refine g.trans_eq ?_
  rw [through_E c (fun x w => sqF (T x w-lineMean c T w))]
  unfold lineLoss
  exact (Lns).cong fun w => Block.centered (Par) (onLine c T w)

#print axioms sums
#print axioms discrepancy
end Prompt
end Grove
end MIPStar.GapFormal.ScalePrice
