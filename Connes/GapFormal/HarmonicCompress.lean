import Connes.GapFormal.HarmonicDistance

/-! costblock.tex eq:blockaux. The integrated compression of the image
is bounded by the corresponding compression before embedding. -/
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


/-- Bound the mixed trace of embedded images by the original sandwich trace (eq:blockaux). -/
theorem sandwich_bound (k : Link a b Q) (T : Op ι) :
    Q.avg (fun u => tr (Tᴴ*image a Q u*T*image b Q u)) ≤ tr (Tᴴ*X*T*Y) := by
  have m (u : ℝ) : tr (Tᴴ*image a Q u*T*image b Q u) =
      ∑ i, ∑ j, level Q (eig a i) u*level Q (eig b j) u*sqF (tile a b T i j) := by
    rw [image_eq,image_eq,Block.weighted]
  have v := Block.weighted a b T (eig a) (eig b)
  rw [act_eig,act_eig] at v
  simp_rw [m,Grid.sum,Grid.mul',kernel_moment Q (k.lr _ _)]
  rw [← v]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (kernel_le (eig_nonneg a i) (eig_nonneg b j)) (sqF_nn _)

omit [DecidableEq ι] in
/-- Rewrite the norm of a projection compression as a trace (eq:blockaux). -/
lemma norm_compress {T : Op ι} (p : Orth T) (r : Xᴴ = X) :
    sqF (T*X*T) = tr (Tᴴ*X*T*X) := by
  rw [square_right p,conjTranspose_mul,r,p.star,← Matrix.mul_assoc,
    rotate _ T]
  simp only [← Matrix.mul_assoc,p.sq]

/-- Compression of the embedded image does not increase the mean squared norm (eq:blockaux). -/
lemma compress_bound (k : Exact Q (eig a)) {T : Op ι} (p : Orth T) :
    Q.avg (fun u => sqF (T*image a Q u*T)) ≤ sqF (T*X*T) := by
  simp_rw [norm_compress p (image_star a Q _),norm_compress p a.posSemidef.isHermitian.eq]
  exact sandwich_bound a a Q ⟨k,k,k⟩ T

/-- The embedding preserves the mean square after fixed right multiplication (eq:blockaux). -/
lemma norm_moment (k : Exact Q (eig a)) (T : Op ι) :
    Q.avg (fun u => sqF (image a Q u*T)) = sqF (X*T) := by
  simp_rw [hs_right T (image_star a Q _),hs_right T a.posSemidef.isHermitian.eq]
  exact trace_moment a Q k _

/-- Commutation with the input implies commutation with the image (eq:blockaux). -/
lemma image_comm {T : Op ι} (p : T*X = X*T) (u : ℝ) :
    T*image a Q u = image a Q u*T := by
  rw [image_eq]
  exact fc_reduce a p (fun x => level Q x u)

#print axioms compress_bound
#print axioms norm_moment
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
