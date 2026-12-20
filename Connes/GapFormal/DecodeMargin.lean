import Connes.GapFormal.DecodeAverage

/-! costrank.tex, covariance and root margins for d=14 and g=4.33. -/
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


/-- Rational upper bound on the incidence correlation (sec:directions). -/
def radius : ℝ := 8053/1000000
/-- Chosen slack in the covariance estimate (sec:directions). -/
def slack : ℝ := 12/1000

/-- The squared correlation fits inside the squared radius (sec:directions). -/
lemma rad_ok : 0 < radius ∧ W.s₀ ≤ radius^2 := by norm_num [radius,W.s₀]
/-- The chosen covariance slack is positive (sec:directions). -/
lemma slack_ok : 0 < slack := by norm_num [slack]

/-- Check the weighted covariance allowance (sec:directions). -/
lemma cov_price (hr : r-2*c ≤ v) (hw : w+gamma*v ≤ θ) (pw : 0 ≤ w)
    (hδ : (1-Grove.h)*e ≤ Grove.h*w)
    (bound : 2*c ≤ (radius+slack)*r + slack⁻¹*e) :
    2*gamma*c ≤ 1003/100000 := by
  rw [show slack⁻¹ = 250/3 by norm_num [slack]] at bound
  simp only [θ,gamma,radius,slack,Grove.h] at hw hδ bound ⊢
  linarith only [hw,hδ,bound,hr,pw]

/-- Control the averaged square root error at degree fourteen (sec:directions). -/
lemma root_price (p : Draw A) (f : A → ℝ) (pos : ∀ i, 0 ≤ f i)
    (hw : w ≤ θ) (hδ : (1-Grove.h)*p.E f ≤ Grove.h*w) :
    p.E (fun i => Grove.h + 2*√(f i)) ≤ 103/10000 := by
  have u := p.nn fun i => sq_nonneg (√(f i)-512/100000)
  simp only [sub_sq,Real.sq_sqrt (pos _),p.sub,p.add,p.scale',p.scale,p.const] at u
  rw [p.add,p.const,p.scale]
  simp only [θ,Grove.h] at hw hδ ⊢
  linarith only [u,hw,hδ]

#print axioms cov_price
#print axioms root_price
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
