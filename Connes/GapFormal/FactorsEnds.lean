import Connes.GapFormal.FactorsTelescope

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Two end potentials. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
open scoped MatrixOrder
set_option maxHeartbeats 1000000

variable {ι κ K : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (ψ : ι × κ → ℂ)
  (M : K → Sample X Y → Op ι) (N : K → Sample X Y → Op κ)

/-- Summing the matched trace-functional weights uses only one side of the matching (lem:expose). -/
lemma marginal_r (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (hN : ∀ z, ∑ k, N k z = 1) :
    ∑ k, joint G ψ (fun _ => 1) (N k) = 1 := by
  unfold joint
  rw [← expect_sum G (fun z k => pair ψ 1 (N k z))]
  simp_rw [← pair_sum_r, hN, pair_one, hψ, expect_const G ht]

/-- The left marginal probabilities of a complete measurement sum to one (lem:expose). -/
lemma marginal_l (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (hM : ∀ z, ∑ k, M k z = 1) :
    ∑ k, joint G ψ (M k) (fun _ => 1) = 1 := by
  unfold joint
  rw [← expect_sum G (fun z k => pair ψ (M k z) 1)]
  simp_rw [← pair_sum_l, hM, pair_one, hψ, expect_const G ht]

/-- Bound the potential with entropy on the left by the scalar entropy term and zero
(lem:expose). -/
lemma potential_left (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (∑ k, joint G ψ (fun z => entropy (M k z)) (N k)) ∈ Set.Icc (p * Real.log p) 0 := by
  constructor
  · have h (k : K) :
        (Real.log p + 1) * joint G ψ (M k) (N k) - p * joint G ψ (fun _ => 1) (N k) ≤
        joint G ψ (fun z => entropy (M k z)) (N k) := by
      unfold joint
      rw [← expect_scale, ← expect_scale G p, ← expect_sub]
      apply expect_mono
      intro z
      simpa only [pair_sub_l, pair_smul_l] using
        pair_le_l ψ (entropy_tangent (mp k z) hp) (np k z)
    have hh := sum_le_sum (s := univ) fun k _ => h k
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmass,
      marginal_r G ψ N ht hψ hN] at hh
    linarith only [hh]
  · apply sum_nonpos
    intro k _
    have h (z : Sample X Y) : M k z ≤ 1 :=
      (single_le_sum (f := fun j => M j z) (fun j _ => mp j z) (mem_univ k)).trans_eq (hM z)
    unfold joint
    apply le_trans _ (expect_const G (n := n) ht 0).le
    apply expect_mono
    intro z
    exact (pair_le_l ψ (entropy_nonpos (mp k z) (h z)) (np k z)).trans_eq (by simp [pair])

/-- Bound the potential with entropy on the right by the scalar entropy term and zero
(lem:expose). -/
lemma potential_right (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (∑ k, joint G ψ (M k) (fun z => entropy (N k z))) ∈ Set.Icc (p * Real.log p) 0 := by
  constructor
  · have h (k : K) :
        (Real.log p + 1) * joint G ψ (M k) (N k) - p * joint G ψ (M k) (fun _ => 1) ≤
        joint G ψ (M k) (fun z => entropy (N k z)) := by
      unfold joint
      rw [← expect_scale, ← expect_scale G p, ← expect_sub]
      apply expect_mono
      intro z
      simpa only [pair_sub_r, pair_smul_r] using
        pair_le_r ψ (mp k z) (entropy_tangent (np k z) hp)
    have hh := sum_le_sum (s := univ) fun k _ => h k
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmass,
      marginal_l G ψ M ht hψ hM] at hh
    linarith only [hh]
  · apply sum_nonpos
    intro k _
    have h (z : Sample X Y) : N k z ≤ 1 :=
      (single_le_sum (f := fun j => N j z) (fun j _ => np j z) (mem_univ k)).trans_eq (hN z)
    unfold joint
    apply le_trans _ (expect_const G (n := n) ht 0).le
    apply expect_mono
    intro z
    exact (pair_le_r ψ (mp k z) (entropy_nonpos (np k z) (h z))).trans_eq (by simp [pair])

/-- All matched potential differences lie between p log p and its negative (lem:expose). -/
theorem potential_bounds (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (∑ k, potential G ψ (M k) (N k)) ∈ Set.Icc (p * Real.log p) (-(p * Real.log p)) := by
  obtain ⟨h₁,h₂⟩ := potential_left G ψ M N ht hψ mp np hM hN hp hmass
  obtain ⟨h₃,h₄⟩ := potential_right G ψ M N ht hψ mp np hM hN hp hmass
  unfold potential
  rw [sum_sub_distrib]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

#print axioms potential_bounds

end MIPStar.GapFormal.Independent
