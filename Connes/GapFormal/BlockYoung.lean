import Connes.GapFormal.BlockCompare

/-! costramp.tex, weighted Cauchy before eq:rampdist. Keeping zero
denominators at zero works also on the nullspaces. -/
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
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

variable {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (L R U : Op ι)

omit [DecidableEq ι] in
/-- Pull real factors out of both arguments of the matrix inner product (eq:rampdist). -/
lemma dot_scale (x y : ℝ) : dot (x • R) (y • L) = x*y*dot R L := by
  rw [dot,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,tr_smul,
    tr_smul,dot]
  ring

omit [DecidableEq ι] in
/-- Bound the weighted squared difference before dividing by either eigenvalue (eq:rampdist). -/
lemma square_weights (x y : ℝ) :
    x^2*y^2*sqF (R-L) ≤ (x^2+y^2)*(y^2*sqF L+x^2*sqF R) := by
  have r := sqF_nn (x^2 • R + y^2 • L)
  rw [plus,sq_scale,sq_scale,dot_scale] at r
  rw [diff]
  linarith only [r]

include p q
omit [DecidableEq ι] in
/-- Weighted Cauchy inequality including the zero eigenvalue cases (eq:rampdist). -/
lemma cauchy_weights : x*y*sqF (R-L) ≤
    (x^2+y^2)*(x⁻¹*y*sqF L+x*y⁻¹*sqF R) := by
  rcases p.eq_or_lt with a|a
  · simp [← a]
  rcases q.eq_or_lt with d|d
  · simp [← d]
  have e := square_weights L R x y
  field_simp
  linarith only [e]

omit [DecidableEq ι] in
/-- Use the balanced scalar bound for matching spectral blocks (eq:rampdist). -/
lemma balanced_weights (k : R-L = (x-y) • U) :
    distance x y * sqF U ≤ sqF (R-L)/2 + (x⁻¹*y*sqF L+x*y⁻¹*sqF R) := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with a|a
  · have r : x = 0 := by nlinarith only [a,sq_nonneg y]
    have s : y = 0 := by nlinarith only [a,sq_nonneg x]
    have d := mul_le_mul_of_nonneg_right (lip p q) (sqF_nn U)
    rw [k,sq_scale]
    simpa [r,s] using d
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ) < 2 by norm_num) a)
  have w := cauchy_weights p q L R
  rw [k,sq_scale] at w ⊢
  have h := mul_le_mul_of_nonneg_right (balanced p q) (sqF_nn U)
  linarith only [h,w]

#print axioms balanced_weights
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
