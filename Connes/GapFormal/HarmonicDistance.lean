import Connes.GapFormal.HarmonicMoment

/-! costblock.tex eq:embed. Compare images in two spectral bases. -/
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


/-- A shared rule reproducing both spectra and their cross terms (eq:embed). -/
structure Link : Prop where
  l : Exact Q (eig a)
  r : Exact Q (eig b)
  lr : ∀ i j, Q.avg (fun u =>
    feature Q.scale (eig a i) u * feature Q.scale (eig b j) u) = coeff (eig a i) (eig b j)

/-- Clear the denominator in the squared kernel distance (eq:embed). -/
lemma gap_eq (x y : ℝ) :
    (x^2+y^2)*gap x y = (x^2-y^2)^2 := by
  unfold gap kernel
  linarith only [congrArg (fun t : ℝ => x*y*t) (coeff_eq x y)]

/-- Bound the kernel distance by twice the squared coordinate difference (eq:embed). -/
lemma gap_cap (x y : ℝ) : gap x y ≤ 2*(x-y)^2 := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with e|e
  · have p : x = 0 := by nlinarith only [e,sq_nonneg y]
    have q : y = 0 := by nlinarith only [e,sq_nonneg x]
    simp [gap,p,q,kernel_diag]
  apply le_of_mul_le_mul_left _ e
  rw [gap_eq]
  linarith only [sq_nonneg ((x-y)^2)]

variable (k : Link a b Q) (T : Op ι)
include k

/-- Average the squared difference of two weighted features (eq:embed). -/
lemma dist (i j : ι) :
    Q.avg (fun u => (level Q (eig a i) u - level Q (eig b j) u)^2) =
    gap (eig a i) (eig b j) := by
  have e (x y : ℝ) : (x-y)^2 = x^2+y^2-2*(x*y) := by ring
  simp_rw [e,Grid.sub,Grid.add,Grid.mul,level_square a Q k.l,level_square b Q k.r,
    kernel_moment Q (k.lr i j)]
  rfl

/-- Resolve integrated image distance into a sum of spectral block distances (eq:embed). -/
lemma distance_sum :
    Q.avg (fun u => sqF (image a Q u*T-T*image b Q u)) =
    ∑ i, ∑ j, gap (eig a i) (eig b j)*sqF (tile a b T i j) := by
  have g (u : ℝ) (i j : ι) : tile a b (image a Q u*T-T*image b Q u) i j =
      (level Q (eig a i) u-level Q (eig b j) u) • tile a b T i j := by
    rw [image_eq,image_eq]
    exact fc_tile a b T (fun x => level Q x u) (fun x => level Q x u) i j
  simp_rw [← Block.resolve a b (image a Q _*T-T*image b Q _),g,Block.sq_scale,Grid.sum,
    Grid.mul',dist a b Q k]

/-- The embedding increases squared intertwining error by at most a factor of two (eq:embed). -/
theorem lipschitz :
    Q.avg (fun u => sqF (image a Q u*T-T*image b Q u)) ≤ 2*sqF (X*T-T*Y) := by
  rw [distance_sum a b Q k,← Block.resolve a b (X*T-T*Y)]
  simp only [Finset.mul_sum,tile_comm,Block.sq_scale,← mul_assoc]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (gap_cap _ _) (sqF_nn _)

#print axioms distance_sum
#print axioms lipschitz
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
