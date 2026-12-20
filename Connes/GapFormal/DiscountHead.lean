import Connes.GapFormal.DiscountBudget

/-! Dinur/paper/costbatch.tex, positive lengths. Charge the initial
length separately. The remaining term q₁ v will pay the fluctuation input. -/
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
open HS Channel Wire Leakage
open Fee Real
namespace Bill

/-- Price including the separately charged first length (sec:ramp). -/
def cost (p v l : ℝ) :=
  (a₁+b₁+q₁)*p + G₀*w*(√(p-v)+√(3*l))^2 + z₀*(1+2*ν-3*w)*l

variable {p v l : ℝ} {D : ℕ → ℝ}

/-- Charge the first length and use the bound for the rest (sec:ramp). -/
lemma head {x z y : ℝ} (h : 0 ≤ D 2) (b : D 1 ≤ p-v)
    (c : x ≤ p+D 1-D 2) (s : z ≤ (√(D 1)+√(3*l))^2)
    (r : y ≤ bound p l D 2) :
    w*(a₁*x+G₀*z) + α*y + q₁*v ≤ cost p v l := by
  have a := mul_le_mul_of_nonneg_left r alpha_pos.le
  have d := mul_le_mul_of_nonneg_right head_le (mul_nonneg w_pos.le h)
  have f := congrArg (fun t => z₀*l*t) wait
  have g := congrArg (fun t => p*t) unroll
  have t := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (c.trans (sub_le_sub (add_le_add le_rfl b) le_rfl)) a_pos.le)
    (mul_le_mul_of_nonneg_left (s.trans
      (pow_le_pow_left₀ (by positivity) (add_le_add (sqrt_le_sqrt b) le_rfl) _)) g_pos.le))
    w_pos.le
  simp only [bound,Nat.cast_ofNat,w,ν,cost,q₁] at a d t ⊢
  dsimp only at f g
  linarith only [a,d,f,g,t]

/-- Isolate the initial term and absorb the shifted coefficient into the tail (sec:ramp). -/
lemma initial (c s x y : ℝ) :
    a₁*(w*c+α*x)+b₁*x+G₀*(w*s+α*y) =
    w*(a₁*c+G₀*s)+α*(u*x+G₀*y) := by
  have g := congrArg (fun t => t*x) unroll
  dsimp only at g
  linarith only [g]

#print axioms head
#print axioms initial
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
