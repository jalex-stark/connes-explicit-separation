import Connes.GapFormal.MarchReference

/-! costshift.tex, eq:jointloss in the costpacked.tex, sec:packed three-block case. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] {J M : Projectors (Q × V) ι} {X : Projectors V ι} (v : ι → ℂ)
    (z : Q × V)
variable (R : Fin 3 → Projectors (Q × V) ι)

/-- Combined root price of mirror disagreement and both sets of reference comparisons
(eq:jointloss). -/
def price (K : Scheme Q V) (J : Projectors (Z) ι) (X : Projectors V ι)
    (M : Projectors (Z) ι) (R : Fin 3 → Projectors (Z) ι) (v : ι → ℂ) :=
  3*√(risk J M v mismatch) + 2*√(refsJ K v R J) + √2*√(refsX K v R X)

/-- eq:jointloss. With three blocks the squared mirror price is nine. -/
theorem joint (h : Apart J M) (g : Apart X M)
    (p : ∀ i, Apart J (R i)) (q : ∀ i, Apart X (R i)) :
    √(energy K J X v) ≤ price K J X M R v := by
  have w := Signal.sum_triangle
    (fun a => mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (other_nn J (M.E a *ᵥ v) a))
    (fun a => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (aux_nn K J X (M.E a *ᵥ v) a))
    (fun a => local_bound K J X (M.E a *ᵥ v) a)
  rw [energy_sum _ _ h g,← mul_sum,← mul_sum,← dispute,
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show √(9:ℝ) = 3 by norm_num] at w
  have e := (sqrt_le_sqrt (aux_drop K v h g)).trans (references K v R p q)
  rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at e
  refine w.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left e (sqrt_nonneg _))).trans ?_)
  rw [mul_add,← mul_assoc,mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold price
  exact le_of_eq (by ring)

#print axioms joint
end MIPStar.GapFormal.ScalePrice.Travel
