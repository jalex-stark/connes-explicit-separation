import Connes.GapFormal.CollisionResult
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype

/-! costrank.tex eq:rank. Decreasing rearrangement on a finite alphabet. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill


/-- Rank indices of a finite alphabet (eq:rank). -/
abbrev Rank (A : Type) [Fintype A] := Fin (Fintype.card A)

variable (u v : A → ℝ)

/-- Permutation listing the alphabet in decreasing order of weight (eq:rank). -/
def order : Rank A ≃ A :=
  (Tuple.sort (fun i => -u ((Fintype.equivFin A).symm i))).trans (Fintype.equivFin A).symm

/-- Weights rearranged in decreasing order (eq:rank). -/
def down (i : Rank A) := u (order u i)

/-- The rearranged vector is antitone (eq:rank). -/
lemma desc : Antitone (down u) := by
  intro i j h
  exact neg_le_neg_iff.mp
    (Tuple.monotone_sort (fun l => -u ((Fintype.equivFin A).symm l)) h)

/-- Sorting preserves total mass (eq:rank). -/
lemma down_sum : ∑ i, down u i = ∑ i, u i := (order u).sum_comp u

/-- Sorting preserves the sum of squared weights (eq:rank). -/
lemma down_mass : mass (down u) = mass u := (order u).sum_comp (fun i => (u i)^2)

/-- A decreasing vector pairs best with the decreasing rearrangement (eq:rank). -/
lemma down_pair {z : Rank A → ℝ} (h : Antitone z) (e : Rank A ≃ A) :
    (∑ i, z i * u (e i)) ≤ inner z (down u) := by
  have g := (h.monovary (desc u)).sum_mul_comp_perm_le_sum_mul
    (σ:=e.trans (order u).symm)
  simpa only [inner,down,Equiv.trans_apply,Equiv.apply_symm_apply] using g

/-- Sorting both vectors bounds the pairing under any matching (eq:rank). -/
lemma down_rearrange (e : Equiv.Perm A) :
    (∑ i, u i * v (e i)) ≤ inner (down u) (down v) := by
  rw [← (order u).sum_comp (fun i => u i * v (e i))]
  exact down_pair v (desc u) ((order u).trans e)

/-- Decreasing rearrangement can only increase the original pairing (eq:rank). -/
theorem down_inner : inner u v ≤ inner (down u) (down v) :=
  down_rearrange u v (Equiv.refl _)

/-- Expand squared distance into the two squared masses and the inner product (eq:rank). -/
lemma dist_eq : dist u v = mass u + mass v - 2*inner u v := by
  simp only [dist,mass,inner,sub_sq,sum_add_distrib,sum_sub_distrib,
    mul_assoc,← Finset.mul_sum]
  ring

/-- Sorting both vectors contracts their Euclidean distance (eq:rank). -/
theorem down_contract : dist (down u) (down v) ≤ dist u v := by
  rw [dist_eq,down_mass,down_mass,dist_eq]
  linarith only [down_inner u v]

#print axioms down_inner
#print axioms down_contract
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
