import Connes.GapFormal.ViewInsertion

/-! Dinur/paper/costcharge.tex eq:capoperators and costweighted.tex.
Order comparison for a discounted positive map, without infinite
matrix sums. The dimension is arbitrary and can be zero. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] {α : ℝ}
open Filter Topology

open BridgeLift

/-- Bound a positive matrix above by the sum of its eigenvalues times the identity
(eq:capoperators). -/
lemma positive_ceiling {X : Op ι} (h : 0 ≤ X) :
    ∃ c : ℝ, 0 ≤ c ∧ X ≤ c • (1 : Op ι) := by
  let c := ∑ i, eig h i
  have e : eig h ≤ c • (1 : ι → ℝ) := by
    intro i
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact single_le_sum (f:=eig h) (fun j _ => eig_nonneg h j) (mem_univ i)
  have g := act_mono h e
  rw [act_eig,map_smul,map_one] at g
  exact ⟨c,sum_nonneg fun i _ => eig_nonneg h i,g⟩

/-- Every Hermitian matrix has a nonnegative scalar upper bound (eq:capoperators). -/
lemma ceiling_exists {X : Op ι} (h : Xᴴ = X) : ∃ c : ℝ, 0 ≤ c ∧ X ≤ c • (1 : Op ι) := by
  have h₁ := Channel.sq_pos h
  have h₂ := Channel.sq_pos (R:=1-X) (by rw [conjTranspose_sub,conjTranspose_one,h])
  obtain ⟨r,hr,hu⟩ := positive_ceiling (add_nonneg (zero_le_one : (0:Op ι) ≤ 1) h₁)
  refine ⟨r,hr,le_trans ?_ hu⟩
  have e : 0 ≤ ((1:Op ι)+X^2-X)+((1:Op ι)+X^2-X) := by
    convert add_nonneg (add_nonneg (zero_le_one : (0:Op ι) ≤ 1) h₁) h₂ using 1
    noncomm_ring
  rw [← two_smul ℝ] at e
  have k := smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) e
  rw [smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at k
  exact sub_nonneg.mp k

/-- Geometrically vanishing upper bounds force a Hermitian matrix below zero (eq:capoperators). -/
lemma squeeze_zero {c : ℝ} {X : Op ι} (h : Xᴴ = X) (ha : 0 ≤ α) (hb : α < 1)
    (g : ∀ n : ℕ, X ≤ (α^n*c) • (1 : Op ι)) : X ≤ 0 := by
  apply form_le h conjTranspose_zero
  intro u
  have ht : Tendsto (fun n : ℕ => α^n*c*N₂ u) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ha hb).mul_const c).mul_const (N₂ u)
  rw [zero_mulVec,iz]
  refine ge_of_tendsto' ht fun n => ?_
  simpa only [smul_mulVec,one_mulVec,ip_smul_r,ip_self] using to_forms (g n) u

/-- The map only needs to preserve upper scalar bounds on the specified input. Also applies to a
conjugation by a contraction (eq:capoperators). -/
theorem remove_tail {X Y : Op ι} (h : Xᴴ = X) (ha : 0 ≤ α) (hb : α < 1)
    (g : X ≤ α • Y)
    (m : ∀ r : ℝ, 0 ≤ r → X ≤ r • (1 : Op ι) → Y ≤ r • (1 : Op ι)) : X ≤ 0 := by
  obtain ⟨c,hc,hu⟩ := ceiling_exists h
  apply squeeze_zero (c:=c) h ha hb
  intro n
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    have he := m (α^n*c) (mul_nonneg (pow_nonneg ha n) hc) ih
    rw [pow_succ',mul_assoc,← smul_smul]
    exact g.trans (smul_le_smul_of_nonneg_left he ha)

#print axioms ceiling_exists
#print axioms remove_tail
end Channel
end MIPStar.GapFormal.ScalePrice
