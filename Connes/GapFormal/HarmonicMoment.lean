import Connes.GapFormal.HarmonicRefund

/-! costblock.tex eq:embed. Mixed and second moments of the feature map. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)


/-- Kernel of the weighted feature functions (eq:embed). -/
def kernel (x y : ℝ) := x*y*coeff x y
/-- Squared distance induced by the kernel (eq:embed). -/
def gap (x y : ℝ) := x^2 + y^2 - 2*kernel x y

/-- On the diagonal the kernel is the squared coordinate (eq:embed). -/
lemma kernel_diag (x : ℝ) : kernel x x = x^2 := by
  unfold kernel
  linarith only [coeff_eq x x]

/-- The kernel is at most the product of nonnegative coordinates (eq:embed). -/
lemma kernel_le {x y : ℝ} (h : 0 ≤ x) (g : 0 ≤ y) : kernel x y ≤ x*y := by
  apply mul_le_of_le_one_right (mul_nonneg h g)
  unfold coeff
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with a|a
  · rw [← a,div_zero]; norm_num
  rw [div_le_iff₀ a]
  linarith only [sq_nonneg (x-y)]

/-- Compute the mixed moment of weighted features (eq:embed). -/
lemma kernel_moment {x y : ℝ}
    (e : Q.avg (fun u => feature Q.scale x u * feature Q.scale y u) = coeff x y) :
    Q.avg (fun u => level Q x u * level Q y u) = kernel x y := by
  rw [kernel,← e,← Grid.mul]
  exact Grid.cong _ fun u => by simp only [level]; ring

/-- Each weighted feature preserves the squared coordinate on average (eq:embed). -/
lemma level_square (k : Exact Q (eig a)) (i : ι) :
    Q.avg (fun u => level Q (eig a i) u ^ 2) = (eig a i)^2 := by
  simp_rw [pow_two (level _ _ _)]
  exact (kernel_moment Q (k i i)).trans (kernel_diag _)

/-- The average operator square of the embedded images is the original square (eq:embed). -/
lemma image_square (k : Exact Q (eig a)) :
    (∑ j, Q.w j • (image a Q (Q.node j))^2) = X^2 := by
  have l : (∑ j, Q.w j • (fun i => level Q (eig a i) (Q.node j))^2) = (eig a)^2 := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    exact level_square a Q k i
  simp_rw [image_eq,← map_pow,← map_smul]
  rw [← map_sum,l,map_pow,act_eig]

/-- Compute the weighted trace moment of the squared images (eq:embed). -/
lemma trace_moment (k : Exact Q (eig a)) (P : Op ι) :
    Q.avg (fun u => tr (P*(image a Q u)^2)) = tr (P*X^2) := by
  rw [Grid.trace]
  simp_rw [← Matrix.mul_smul,← Matrix.mul_sum,image_square a Q k]

#print axioms trace_moment
#print axioms kernel_moment
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
