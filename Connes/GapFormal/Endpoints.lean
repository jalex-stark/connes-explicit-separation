import Connes.GapFormal.Transition
import Connes.GapFormal.Flags

/-! Dinur/paper/power.tex, lem:expose. Endpoint entropy bounds under matching.
The single tangent at p works for every label, including those of zero mass. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
open scoped MatrixOrder
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  (G : Game X Y A B) (ψ : ι × κ → ℂ)
  (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)

/-- Summing the matched trace-functional weights uses only one side of the matching (lem:expose). -/
lemma marginal_r (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (hN : ∀ z, ∑ k, N k z = 1) :
    ∑ k, joint G ψ (fun _ => 1) (N k) = 1 := by
  unfold joint
  rw [← expect_sum G (fun z k => pair ψ 1 (N k z))]
  simp_rw [← pair_sum_r, hN, pair_one, hψ, expect_const G ht]

/-- Summing the left label masses gives the full unit mass (lem:expose). -/
lemma marginal_l (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (hM : ∀ z, ∑ k, M k z = 1) :
    ∑ k, joint G ψ (M k) (fun _ => 1) = 1 := by
  unfold joint
  rw [← expect_sum G (fun z k => pair ψ (M k z) 1)]
  simp_rw [← pair_sum_l, hM, pair_one, hψ, expect_const G ht]

end MIPStar.GapFormal
