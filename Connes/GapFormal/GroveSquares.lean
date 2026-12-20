import Connes.GapFormal.SchurCompression

/-! Dinur/paper/costgrove.tex. The two-variable matrix inequality
for the compressed action, by a sum of two positive squares. -/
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

omit [DecidableEq ι] in
/-- Bound the compressed quadratic expression by completing two positive squares (sec:grove). -/
theorem two_squares {X : Op ι} (h : 0 ≤ X) (U V : Op ι) :
    let B := U-X*V
    (3:ℝ) • (Bᴴ*B) - (2:ℝ) • (Bᴴ*X*B) + Uᴴ*V + Vᴴ*U - Vᴴ*V ≤
    (4:ℝ) • (Uᴴ*U) := by
  intro B
  let Y := V-X*V
  have p := gram_nn (U-Y)
  have q := sand_nn h (U+Y)
  refine sub_nonneg.mp ((add_nonneg p (add_nonneg q q)).trans_eq ?_)
  have t (Z : Op ι) : (3:ℝ) • Z = Z+Z+Z := by module
  have s (Z : Op ι) : (4:ℝ) • Z = Z+Z+Z+Z := by module
  simp only [t,s,two_smul,B,Y,conjTranspose_sub,conjTranspose_add,conjTranspose_mul,
    h.posSemidef.isHermitian.eq]
  noncomm_ring

#print axioms two_squares
end Grove
end MIPStar.GapFormal.ScalePrice
