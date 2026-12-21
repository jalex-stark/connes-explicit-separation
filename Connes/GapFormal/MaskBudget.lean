import Connes.GapFormal.FactorsCost
import Connes.GapFormal.Endpoints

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
  exact Independent.flag_budget (G := fun _ : Fin n => G) ψ M N (fun _ => ht)
    hψ l hL hR mp np hM hN hp hmass

end MIPStar.GapFormal.ScalePrice
