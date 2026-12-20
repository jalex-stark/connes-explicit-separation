import Connes.GapFormal.PositiveMean

/-! Dinur/paper/costgrove.tex eq:larger. Spectral order in both
directions, including zeros. -/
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

open BridgeLift Unitary
variable {X : Op ι} (h : 0 ≤ X) (u v : ι → ℝ)

/-- Positivity in the eigenbasis forces every diagonal coordinate nonnegative (eq:larger). -/
lemma reflect_pos (k : 0 ≤ act h u) : 0 ≤ u := by
  have r := k.posSemidef
  change (conjStarAlgAut ℂ _ h.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ u))).PosSemidef at r
  rw [conjStarAlgAut_apply,isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff] at r
  exact fun i => Complex.zero_le_real.mp (r i)

/-- Reflect operator order back to coordinatewise order (eq:larger). -/
lemma reflect_le (k : act h u ≤ act h v) : u ≤ v := by
  rw [← sub_nonneg,← map_sub] at k
  exact sub_nonneg.mp (reflect_pos h _ k)

/-- An identity upper bound puts every eigenvalue below one (eq:larger). -/
lemma spectrum_upper (k : X ≤ 1) (i : ι) : eig h i ≤ 1 :=
  reflect_le h (eig h) 1 (by rw [act_eig,map_one]; exact k) i

/-- A scalar lower bound holds for every eigenvalue (eq:larger). -/
lemma spectrum_lower (c : ℝ) (k : c • (1:Op ι) ≤ X) (i : ι) : c ≤ eig h i := by
  simpa only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using
    reflect_le h (c • 1) (eig h) (by rw [map_smul,map_one,act_eig]; exact k) i

#print axioms reflect_le
#print axioms spectrum_upper
#print axioms spectrum_lower
end Grove
end MIPStar.GapFormal.ScalePrice
