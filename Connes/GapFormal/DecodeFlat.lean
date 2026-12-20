import Connes.GapFormal.DecodeTwoBounds

/-! costrank.tex, eq:rank. Flatten the largest mass to the second. -/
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

variable [Nontrivial A]


variable (z : Rank A → ℝ)

/-- Reduce the first entry to the value of the second (eq:rank). -/
def flat (i : Rank A) := z i - if i = one A then spread z else 0

/-- The first entry after flattening is the former second entry (eq:rank). -/
lemma flat_head : flat z (one A) = z (two A) := by
  simp only [flat,ite_true,spread,sub_sub_cancel]

/-- Every flattened entry is at most the original second entry (eq:rank). -/
lemma flat_le (h : Shape z) (i : Rank A) : flat z i ≤ z (two A) := by
  by_cases e : i = one A
  · rw [e,flat_head]
  rw [flat,if_neg e,sub_zero]
  exact h.anti (second_le e)

/-- Flattening preserves decreasing order (eq:rank). -/
lemma flat_desc (h : Shape z) : Antitone (flat z) := by
  intro i j k
  by_cases e : i = one A
  · rw [e,flat_head]
    exact flat_le z h j
  have u : j ≠ one A := ne_of_gt ((lt_of_le_of_ne (first_le i) (Ne.symm e)).trans_le k)
  rw [flat,flat,if_neg e,if_neg u,sub_zero,sub_zero]
  exact h.anti k

/-- Compute the inner product lost in flattening the leading coordinate (eq:rank). -/
lemma flat_inner (v : Rank A → ℝ) :
    inner v (flat z) = inner v z - v (one A)*spread z := by
  simp [inner,flat,mul_sub,mul_ite,sum_sub_distrib]

omit [Nontrivial A] in
/-- Self pairing is squared mass (eq:rank). -/
lemma inner_self (u : A → ℝ) : inner u u = mass u := by simp only [inner,mass,pow_two]

/-- Bound squared mass using the first gap and remaining mass (eq:rank). -/
lemma shape_mass (h : Shape z) :
    2*mass z ≤ 1+(spread z)^2-(1+spread z)*rest z := by
  have k : inner z (flat z) ≤ z (two A) := by
    have e := sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (flat_le z h i) (h.pos i)
    rw [← Finset.sum_mul,h.total,one_mul] at e
    exact e
  rw [flat_inner,inner_self] at k
  unfold spread at k
  unfold spread rest
  linarith only [k]

#print axioms flat_desc
#print axioms shape_mass
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
