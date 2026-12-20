import Connes.GapFormal.WideData

/-! costrank.tex. Covariance and collision costs at fee two thirds of theta. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

/-- Raw score threshold set to two thirds of the terminal weight (sec:directions). -/
def fee : ℝ := 2*θ/3
variable {b a c G d t w s l x y z e r u v : ℝ}


/-- Derive the rank comparison at the lower raw threshold (sec:directions). -/
lemma rank_main (hw : 1-x+gamma*(x-y) ≤ fee) (hy : y ≤ u+c)
    (hu : u ≤ z-b*(b-w)/2) (hz : 2*z ≤ 1+b^2-(1+b)*l)
    (hx : 2*x ≥ 2*z+(r-b^2)+(t-l^2)) :
    1-2*fee ≤ main b l w r t+2*gamma*c := by
  unfold main diff gamma
  unfold gamma at hw
  linarith only [hw,hy,hu,hz,hx]

/-- The raw rank and covariance allowances contradict the threshold inequality (sec:directions). -/
lemma incompatible (p : 1-2*fee ≤ x+2*gamma*c) (q : 2*gamma*c ≤ 5/100)
    (k : x < 24/100) : False := by
  unfold fee θ at p
  linarith only [p,q,k]

/-- Pay for the covariance term at the raw collision rate (sec:directions). -/
lemma cov_price (hr : r-2*c ≤ v) (hw : w+gamma*v ≤ fee) (pw : 0 ≤ v)
    (hδ : (1-Grove.Raw.err)*e ≤ Grove.Raw.err*w)
    (bound : 2*c ≤ (radius+slack)*r + slack⁻¹*e) :
    2*gamma*c ≤ 5/100 := by
  rw [show slack⁻¹ = 100/7 by norm_num [slack]] at bound
  simp only [fee,θ,gamma,radius,slack,Grove.Raw.err] at hw hδ bound ⊢
  linarith only [hw,hδ,bound,hr,pw]

/-- Bound the root collision correction for raw reports (sec:directions). -/
lemma root_price (p : Draw A) (f : A → ℝ) (pos : ∀ i, 0 ≤ f i)
    (hw : w ≤ fee) (hδ : (1-Grove.Raw.err)*p.E f ≤ Grove.Raw.err*w) :
    p.E (fun i => Grove.Raw.err + 2*√(f i)) ≤ 51/1000 := by
  have u := p.nn fun i => sq_nonneg (√(f i)-243/10000)
  simp only [sub_sq,Real.sq_sqrt (pos _),p.sub,p.add,p.scale',p.scale,p.const] at u
  rw [p.add,p.const,p.scale]
  simp only [fee,θ,Grove.Raw.err] at hw hδ ⊢
  linarith only [u,hw,hδ]


#print axioms incompatible
#print axioms cov_price
#print axioms root_price
end MIPStar.GapFormal.ScalePrice.Wide
