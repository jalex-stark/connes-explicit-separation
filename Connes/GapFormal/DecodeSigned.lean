import Connes.GapFormal.DecodeSupport

/-! costrank.tex eq:signed. Combine the two upper bounds for the modal probability. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable {b a c G d t w s l x y z e r u v : ℝ}


/-- Combine the two modal bounds with the supporting line (eq:signed). -/
lemma Support.line (h : Support G d a c t) (p : 0 ≤ l) (q : 0 ≤ e)
    (cp : 0 ≤ c) (f : s ≤ 1) (k : w ≤ b*s+e) (g : w ≤ s+l) :
    G*w ≤ t*s + d*(b-a)^2 + c*l + d*l^2/4 + G*e := by
  rcases le_or_gt t (G*b) with m|m
  · have r := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr m)
    linarith only [h.high b,r,mul_nonneg cp p,mul_nonneg h.dp.le (sq_nonneg l),
      mul_le_mul_of_nonneg_left k h.gp]
  have u : b < 1 := by
    by_contra! a
    linarith only [m,h.tu,mul_le_mul_of_nonneg_left a h.gp]
  have v := mul_le_mul_of_nonneg_right (h.minor u.le) p
  have i := mul_le_mul_of_nonneg_left (h.finish (b:=b) p) (sub_nonneg.mpr u.le)
  have j := mul_le_mul_of_nonneg_left (show w - e ≤ s+l by linarith only [q,g])
    (sub_nonneg.mpr m.le)
  have y := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h.tu)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr u)
  linarith only [v,i,j,y]

/-- Numerical parameters for n=18, degree 14 (eq:signed). -/
def gamma : ℝ := 433/100
/-- Excess price assigned to directional change (eq:signed). -/
def diff : ℝ := 333/100
/-- Boundary separating the direct and supporting line estimates (eq:signed). -/
def limit : ℝ := 656/1000
/-- Linear choice of the supporting point (eq:signed). -/
def pivot (x : ℝ) := 395/1000*x
/-- Coefficient of the linear error term (eq:signed). -/
def priceC (x : ℝ) := 1+x-diff*(1-x)/4
/-- Coefficient multiplying the modal bound (eq:signed). -/
def priceT (x : ℝ) := (gamma*x)*pivot x+(gamma*x)^2/(4*diff)

#print axioms Support.line
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
