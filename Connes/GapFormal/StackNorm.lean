import Connes.GapFormal.DualTest
import Connes.GapFormal.QuadraticMean

/-! Dinur/paper/costdirect.tex, the three-term comparison between
two successes and the change of vector in the endpoint comparison. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real
namespace Stack
variable {A ι : Type} [Fintype A] [Fintype ι]
  (H K : Stack A ι) (u v : ι → ℂ)

/-- Squared triangle inequality for complex vectors (sec:direct). -/
lemma vector_add : N₂ (u+v) ≤ (√(N₂ u)+√(N₂ v))^2 := by
  have h := le_sqrt_of_sq_le (cauchy u v)
  rw [sqrt_mul (sq_nonnegative _)] at h
  rw [sq_plus,add_sq,sq_sqrt (sq_nonnegative _),sq_sqrt (sq_nonnegative _)]
  linarith only [h]

/-- Squared distance is independent of the order of subtraction (sec:direct). -/
lemma flip_sub : N₂ (u-v) = N₂ (v-u) := by rw [sq_sub,sq_sub,ip_sym u,add_comm (N₂ u)]

/-- Triangle inequality for the square root of the vector energy (sec:direct). -/
lemma triangle (w : ι → ℂ) :
    √(N₂ (u-w)) ≤ √(N₂ (u-v))+√(N₂ (v-w)) := by
  exact sqrt_le_iff.mpr ⟨by positivity,by simpa using vector_add (u-v) (v-w)⟩

/-- Normalize by the square root of two as in eq:dualtest. -/
def size (X : A → ι → ℂ) := √(∑ a, N₂ (X a))/√2

/-- Stack size is subadditive (sec:direct). -/
lemma size_add (X Y : A → ι → ℂ) :
    size (X+Y) ≤ size X+size Y := by
  rw [size,size,size,← add_div]
  exact div_le_div_of_nonneg_right
    (sum_triangle (fun _ => sq_nonnegative _) (fun _ => sq_nonnegative _)
      (fun a => vector_add _ _)) (sqrt_nonneg _)

/-- Applying one orthogonal cut to the entire stack contracts its size (sec:direct). -/
lemma size_cut {E : Op ι} (h : Orth E) (X : A → ι → ℂ) :
    size (fun a => E *ᵥ X a) ≤ size X :=
  div_le_div_of_nonneg_right (sqrt_le_sqrt (sum_le_sum fun a _ => h.contract (X a)))
    (sqrt_nonneg _)

/-- The stack of projected components costs at most the vector norm divided by the square root of
two (sec:direct). -/
lemma size_move : size (fun a => H.E a *ᵥ u) ≤ √(N₂ u)/√2 :=
  div_le_div_of_nonneg_right (sqrt_le_sqrt (H.contraction u)) (sqrt_nonneg _)

/-- Labelwise difference restricted to simultaneous success (sec:direct). -/
def delta (a : A) := (H.E a*K.S) *ᵥ u - (H.S*K.E a) *ᵥ v

/-- The normalized stack size is the root of half the summed distance (sec:direct). -/
lemma size_delta : size (H.delta K u v) = √(H.dist K u v/2) :=
  (sqrt_div (sum_nonneg fun _ _ => sq_nonnegative _ : 0 ≤ H.dist K u v) 2).symm

/-- The two-vector comparison distance is nonnegative (sec:direct). -/
lemma dist_nn : 0 ≤ H.dist K u v := sum_nonneg fun _ _ => sq_nonnegative _

/-- At a common vector the size equals the norm of the mismatch component (sec:direct). -/
lemma delta_self (h : H.Across K) :
    size (H.delta K u u) = √(N₂ (H.miss K *ᵥ u)) := by
  rw [size_delta,h.same,mul_div_cancel_left₀ _ (by norm_num)]

/-- Exchanging the families and vectors leaves the size unchanged (sec:direct). -/
lemma delta_symm (h : H.Across K) :
    size (H.delta K u v) = size (K.delta H v u) := by
  unfold size
  congr 2
  refine sum_congr rfl fun a _ => ?_
  rw [delta,delta,h.lump,h.symm.lump,flip_sub]

/-- The two-vector size controls mismatch at their midpoint (sec:direct). -/
theorem midpoint (h : H.Across K) :
    √(N₂ (H.miss K *ᵥ ((1/2:ℝ) • (u+v)))) ≤ size (H.delta K u v) := by
  rw [size_delta]
  exact sqrt_le_sqrt ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (h.dualtest u v))

end Stack
#print axioms Stack.size_add
#print axioms Stack.delta_self
#print axioms Stack.midpoint
end MIPStar.GapFormal.ScalePrice
