import Connes.GapFormal.LinearFlags

/-! Dinur/paper/costrest.tex eq:inspect. The accepting comparison at the
inspected positions is a tuple equality. Group by that tuple and the
one fresh answer, preserving the entire linear payment. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

/-- The tangent to -2 x log x at p, evaluated at m (eq:inspect). -/
def budget (p m : ℝ) := 2*(p-(Real.log p+1)*m)

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {K : Type} [Fintype K]

variable [Nonempty X] [Nonempty Y] {G : Game X Y A B} {k : X → Y → A → B → ℝ} {t : ℝ}

/-- Entropy costs summed against any complete, common label measurement (eq:inspect). -/
theorem UnitCost.matching (hw : UnitCost G k t) (ht : G.total ≠ 0) (hn : 0 ≤ t)
    (ψ : ι × κ → ℂ) (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)
    (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n)) (hl : l.Nodup)
    (e : K → Fin n → A → Sample n X Y → Op ι) (f : K → Fin n → B → Sample n X Y → Op κ)
    (hL : ∀ i ∈ l, ∀ c, LeftAt i (M c)) (hR : ∀ i ∈ l, ∀ c, RightAt i (N c))
    (mp : ∀ c z, 0 ≤ M c z) (np : ∀ c z, 0 ≤ N c z)
    (hM : ∀ z, ∑ c, M c z = 1) (hN : ∀ z, ∑ c, N c z = 1)
    (he : ∀ i ∈ l, ∀ c j u, LeftAt i (e c j u)) (hf : ∀ i ∈ l, ∀ c j v, RightAt i (f c j v))
    (ep : ∀ c j u z, 0 ≤ e c j u z) (fp : ∀ c j v z, 0 ≤ f c j v z)
    (et : ∀ c j z, ∑ u, e c j u z = M c z) (ft : ∀ c j z, ∑ v, f c j v z = N c z)
    {p m : ℝ} (hp : 0 < p) (hm : ∑ c, joint (copies n G) ψ (M c) (N c) = m) :
    (∑ i ∈ l.toFinset, ∑ c, valueAt G k ψ i (e c i) (f c i)) ≤ t * budget p m := by
  have h := sum_le_sum (s := univ) fun c _ =>
    hw.telescope ht ψ l hl (M c) (N c) (e c) (f c)
      (fun i hi => hL i hi c) (fun i hi => hR i hi c)
      (fun i hi => he i hi c) (fun i hi => hf i hi c) (ep c) (fp c) (et c) (ft c)
  rw [sum_comm (t := l.toFinset),← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (flag_budget (G := copies n G) ψ M N (fun _ => ht) hψ l hL hR mp np hM hN hp hm) hn)

end MIPStar.GapFormal.ScalePrice
