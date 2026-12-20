import Connes.GapFormal.ParameterMean

/-! Dinur/paper/costdecode.tex. The sharp centered incidence
estimate for vector arrays, in terms of the within-line variance. -/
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

/-- Mean vector along a line (sec:label). -/
def meanLine (f : Point F → ι → ℂ) (w : Line F) := (Par).mean fun t => f (point c w t)

omit [Fintype ι] in
/-- The mean of line means is the uniform point mean (sec:label). -/
lemma mean_line (f : Point F → ι → ℂ) : (Lns).mean (meanLine c f) = (Pts).mean f := by
  funext i
  apply Complex.ext
  · simp only [meanLine,(mean_coords ..).1]
    exact points c (fun x => (f x i).re)
  · simp only [meanLine,(mean_coords ..).2]
    exact points c (fun x => (f x i).im)

/-- Split point variance into between-line and within-line components (sec:label). -/
lemma variance_split (f : Point F → ι → ℂ) :
    var (Pts) f = var (Lns) (meanLine c f) +
      (Lns).E (fun w => var (Par) (fun t => f (point c w t))) := by
  simp only [var,mean_line,Draw.sub,points c (fun x => N₂ (f x))]
  unfold meanLine
  abel

/-- Square root of the ratio in the centered incidence bound (sec:label). -/
def ratio := √(W.s₀/(1-W.s₀))

/-- The incidence ratio is nonnegative (sec:label). -/
lemma ratio_nn : 0 ≤ ratio := sqrt_nonneg _

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply the scalar incidence bound to a vector array (sec:label). -/
theorem vector_along (f : Point F → ι → ℂ) :
    var (Lns) (meanLine c f) ≤ W.s₀*var (Pts) f := by
  simp only [var_coords,Finset.mul_sum,mul_add,meanLine,(mean_coords ..).1,(mean_coords ..).2]
  exact sum_le_sum fun i _ => add_le_add
    (along_bound c q fun x => (f x i).re) (along_bound c q fun x => (f x i).im)

/-- Bound variation of line means by the mean within-line variance (sec:label). -/
theorem centered_along (f : Point F → ι → ℂ) :
    √(var (Lns) (meanLine c f)) ≤
    ratio * √((Lns).E (fun w => var (Par) (fun t => f (point c w t)))) := by
  have a := vector_along c q f
  rw [variance_split c f] at a
  unfold ratio
  rw [← sqrt_mul (by norm_num [W.s₀] : 0 ≤ W.s₀/(1-W.s₀)),div_mul_eq_mul_div]
  apply sqrt_le_sqrt
  rw [le_div_iff₀ (by norm_num [W.s₀])]
  linarith only [a]

#print axioms vector_along
#print axioms centered_along
end Grove
end MIPStar.GapFormal.ScalePrice
