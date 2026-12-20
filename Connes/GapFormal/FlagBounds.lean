import Connes.GapFormal.Endpoints

/-! Dinur/paper/power.tex lem:expose. Matched outcomes contribute their
actual probability at both ends of the mixed exposure. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Finset
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B}
  (ψ : ι × κ → ℂ) (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)

/-- The two endpoint entropy contributions share the same match probability (lem:expose). -/
theorem flag_budget (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n))
    (hL : ∀ i ∈ l, ∀ k, LeftAt i (M k)) (hR : ∀ i ∈ l, ∀ k, RightAt i (N k))
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (∑ k, (potential G ψ (M k) (lastFlag G l (N k)) -
      potential G ψ (firstFlag G l (M k)) (N k))) ≤ 2 * p * (-Real.log p) := by
  have hl := potential_bounds G ψ (fun k => firstFlag G l (M k)) N ht hψ
    (fun k => first_pos G l (mp k)) np
    (fun z => (first_sum G l M hM z).trans (congrFun (first_one G l) z)) hN hp
    ((sum_congr rfl fun k _ => joint_first G ψ ht l (M k) (fun i hi => hR i hi k)).trans hmass)
  have hr := potential_bounds G ψ M (fun k => lastFlag G l (N k)) ht hψ
    mp (fun k => last_pos G l (np k)) hM
    (fun z => (last_sum G l N hN z).trans (congrFun (last_one G l) z)) hp
    ((sum_congr rfl fun k _ => joint_last G ψ ht l (fun i hi => hL i hi k) (N k)).trans hmass)
  rw [sum_sub_distrib]
  linarith only [hl.1,hr.2]

variable [Nonempty A] [Nonempty B] {ρ δ a : ℝ}

/-- Sum the one-label telescope and use the matched entropy budget (lem:expose). -/
theorem matching_exposure (ht : G.total ≠ 0) (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ)
    (mc : Correlation G ρ) (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n)) (hl : l.Nodup)
    (e : K → Fin n → A → Sample n X Y → Op ι) (f : K → Fin n → B → Sample n X Y → Op κ)
    (hL : ∀ i ∈ l, ∀ k, LeftAt i (M k)) (hR : ∀ i ∈ l, ∀ k, RightAt i (N k))
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    (he : ∀ i ∈ l, ∀ k j u, LeftAt i (e k j u)) (hf : ∀ i ∈ l, ∀ k j v, RightAt i (f k j v))
    (ep : ∀ k j u z, 0 ≤ e k j u z) (fp : ∀ k j v z, 0 ≤ f k j v z)
    (et : ∀ k j z, ∑ u, e k j u z = M k z) (ft : ∀ k j z, ∑ v, f k j v z = N k z)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (1-ρ) * (a*(1-a)*δ*l.length*p -
      (1-a) * ∑ i ∈ l.toFinset, ∑ k, miss G ψ i (e k i) (f k i)) ≤
    a * (2*p*(-Real.log p)) := by
  have h := sum_le_sum (s := univ) fun k _ =>
    telescope ht hq hd mc hr hu ha hb ψ l hl (M k) (N k) (e k) (f k)
      (fun i hi => hL i hi k) (fun i hi => hR i hi k)
      (fun i hi => he i hi k) (fun i hi => hf i hi k) (ep k) (fp k) (et k) (ft k)
  rw [← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,hmass,
    ← Finset.mul_sum,sum_comm (s := univ) (t := l.toFinset),← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (flag_budget ψ M N ht hψ l hL hR mp np hM hN hp hmass) ha.le)

#print axioms flag_budget
#print axioms matching_exposure
end MIPStar.GapFormal
