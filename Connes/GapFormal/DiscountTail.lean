import Connes.GapFormal.ChargeRates

/-! Dinur/paper/costbatch.tex. A scalar comparison on the tail,
using the supremum of the excess over a proposed upper bound. -/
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

/-- Compare a bounded discounted tail with a majorant from length two onward (sec:ramp). -/
lemma comparison (V B : ℕ → ℝ) (M : ℝ) (h : ∀ j ≥ 2, V j ≤ M)
    (nn : ∀ j ≥ 2, 0 ≤ B j)
    (step : ∀ j ≥ 2, V j-B j ≤ α*(V (j+1)-B (j+1))) :
    ∀ j ≥ 2, V j ≤ B j := by
  let s := {x | ∃ j ≥ 2, x = V j-B j}
  have bdd : BddAbove s := by
    refine ⟨M,?_⟩
    rintro x ⟨j,hj,rfl⟩
    exact (sub_le_self _ (nn j hj)).trans (h _ hj)
  have a (j) (hj : 2 ≤ j) : V j-B j ≤ sSup s :=
    le_csSup bdd ⟨j,hj,rfl⟩
  have p : sSup s ≤ α*sSup s := by
    apply csSup_le (show s.Nonempty from ⟨_,2,le_rfl,rfl⟩)
    rintro x ⟨j,hj,rfl⟩
    exact (step j hj).trans (mul_le_mul_of_nonneg_left (a _ (by omega)) alpha_pos.le)
  have n : sSup s ≤ 0 := by
    by_contra! k
    exact (mul_lt_of_lt_one_left k alpha_lt).not_ge p
  exact fun j hj => sub_nonpos.mp ((a j hj).trans n)

/-- Separate the two root costs with the selected discrepancy price (sec:ramp). -/
theorem absorb {d e : ℝ} (p : 0 ≤ d) (q : 0 ≤ e) :
    G₀*(√d+√e)^2 ≤ H₀*d + z₀*e := by
  have h := sq_nonneg ((H₀-G₀)*√d-G₀*√e)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt p,sq_sqrt q] at h
  rw [add_sq,sq_sqrt p,sq_sqrt q,z₀,div_mul_eq_mul_div]
  rw [← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hg)]
  linarith only [h]

#print axioms comparison
#print axioms absorb
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
