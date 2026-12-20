import Connes.GapFormal.FlagBounds

/-! Dinur/paper/costrest.tex eq:inspect. Apply the entropy tangent at
the single global passing mass before averaging any masks. The affine
estimate is valid even on branches with zero conditional pass probability. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
open scoped MatrixOrder
set_option maxHeartbeats 900000

/-- The tangent to -2 x log x at p, evaluated at m (eq:inspect). -/
def budget (p m : ℝ) := 2*(p-(Real.log p+1)*m)

section
variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  (G : Game X Y A B) (ψ : ι × κ → ℂ)
  (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)

/-- Bound the left entropy contribution by its tangent and zero (eq:inspect). -/
private lemma potential_left (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p m : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = m) :
    (∑ k, joint G ψ (fun z => entropy (M k z)) (N k)) ∈ Set.Icc ((Real.log p+1)*m-p) 0 := by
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
    have h (z : Sample n X Y) : M k z ≤ 1 :=
      (single_le_sum (f := fun j => M j z) (fun j _ => mp j z) (mem_univ k)).trans_eq (hM z)
    unfold joint
    apply le_trans _ (expect_const G (n := n) ht 0).le
    apply expect_mono
    intro z
    exact (pair_le_l ψ (entropy_nonpos (mp k z) (h z)) (np k z)).trans_eq (by simp [pair])

/-- Bound the right entropy contribution by its tangent and zero (eq:inspect). -/
private lemma potential_right (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p m : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = m) :
    (∑ k, joint G ψ (M k) (fun z => entropy (N k z))) ∈ Set.Icc ((Real.log p+1)*m-p) 0 := by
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
    have h (z : Sample n X Y) : N k z ≤ 1 :=
      (single_le_sum (f := fun j => N j z) (fun j _ => np j z) (mem_univ k)).trans_eq (hN z)
    unfold joint
    apply le_trans _ (expect_const G (n := n) ht 0).le
    apply expect_mono
    intro z
    exact (pair_le_r ψ (mp k z) (entropy_nonpos (np k z) (h z))).trans_eq (by simp [pair])

/-- Both entropy potentials use the same tangent (eq:inspect). -/
private theorem potential_bounds (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p m : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = m) :
    (∑ k, potential G ψ (M k) (N k)) ∈ Set.Icc ((Real.log p+1)*m-p) (-((Real.log p+1)*m-p)) := by
  obtain ⟨h₁,h₂⟩ := potential_left G ψ M N ht hψ mp np hM hN hp hmass
  obtain ⟨h₃,h₄⟩ := potential_right G ψ M N ht hψ mp np hM hN hp hmass
  unfold potential
  rw [sum_sub_distrib]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end
section
variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B}
  (ψ : ι × κ → ℂ) (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)

/-- The two endpoint entropy contributions share the same match probability (eq:inspect). -/
theorem tangent_flags (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n))
    (hL : ∀ i ∈ l, ∀ k, LeftAt i (M k)) (hR : ∀ i ∈ l, ∀ k, RightAt i (N k))
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p m : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = m) :
    (∑ k, (potential G ψ (M k) (lastFlag G l (N k)) -
      potential G ψ (firstFlag G l (M k)) (N k))) ≤ budget p m := by
  have hl := potential_bounds G ψ (fun k => firstFlag G l (M k)) N ht hψ
    (fun k => first_pos G l (mp k)) np
    (fun z => (first_sum G l M hM z).trans (congrFun (first_one G l) z)) hN hp
    ((sum_congr rfl fun k _ => joint_first G ψ ht l (M k) (fun i hi => hR i hi k)).trans hmass)
  have hr := potential_bounds G ψ M (fun k => lastFlag G l (N k)) ht hψ
    mp (fun k => last_pos G l (np k)) hM
    (fun z => (last_sum G l N hN z).trans (congrFun (last_one G l) z)) hp
    ((sum_congr rfl fun k _ => joint_last G ψ ht l (fun i hi => hL i hi k) (N k)).trans hmass)
  rw [sum_sub_distrib]
  unfold budget
  linarith only [hl.1,hr.2]

#print axioms tangent_flags
end
end MIPStar.GapFormal.ScalePrice
