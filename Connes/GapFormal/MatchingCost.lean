import Connes.GapFormal.ShiftFlags

/-! Dinur/paper/costexpose.tex, eq:expbudget. Sum the matching branches and
then charge the two endpoint potentials to the *same* pass probability. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur.Bridge Connes.Dinur.Transfer
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder Classical
set_option maxHeartbeats 1300000

variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  {G : Game X Y A B} {r : Rates} {a : Price} {w : X → Y → ℝ}

/-- Change of measure for the complete pass event on the chosen subset (eq:expbudget). -/
lemma shifted_survive [DecidableEq K] (G : Game X Y A B) (S : Play n X Y A B ι κ)
    (w : X → Y → ℝ) (T : Finset (Fin n)) (s : Sample n X Y → (Fin n → A) → K)
    (t : Sample n X Y → (Fin n → B) → K)
    (h : ∀ z u v, s z u = t z v ↔ AllAt G T z u v) (i : Fin n) :
    (∑ k, shifted G S.ψ w i (coarse (alice S) s k) (coarse (bob S) t k)) =
      tilted G S w T i := by
  unfold shifted tilted coarse
  rw [← expect_sum G (fun z k => w (z i).1 (z i).2 *
    pair S.ψ (Connes.Dinur.BridgeJoin.group (alice S z).E (s z) k)
      (Connes.Dinur.BridgeJoin.group (bob S z).E (t z) k))]
  simp only [← Finset.mul_sum, Connes.Dinur.BridgeJoin.group_match, h]
  rfl

variable [Nonempty X] [Nonempty Y]

/-- The entropy bound is independent of the size of the common summary alphabet (eq:expbudget). -/
theorem LocalCost.matching (hw : LocalCost G r a w) (ht : G.total ≠ 0)
    (ψ : ι × κ → ℂ) (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)
    (hψ : Connes.Dinur.BridgeJoin.sq ψ = 1) (l : List (Fin n)) (hl : l.Nodup)
    (e : K → Fin n → A → Sample n X Y → Op ι) (f : K → Fin n → B → Sample n X Y → Op κ)
    (hL : ∀ i ∈ l, ∀ k, LeftAt i (M k)) (hR : ∀ i ∈ l, ∀ k, RightAt i (N k))
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    (he : ∀ i ∈ l, ∀ k j u, LeftAt i (e k j u)) (hf : ∀ i ∈ l, ∀ k j v, RightAt i (f k j v))
    (ep : ∀ k j u z, 0 ≤ e k j u z) (fp : ∀ k j v z, 0 ≤ f k j v z)
    (et : ∀ k j z, ∑ u, e k j u z = M k z) (ft : ∀ k j z, ∑ v, f k j v z = N k z)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    Dues r a (∑ i ∈ l.toFinset, ∑ k, miss G ψ i (e k i) (f k i))
      (2 * (p * (-Real.log p))) (∑ i ∈ l.toFinset, ∑ k, shifted G ψ w i (M k) (N k)) := by
  have h := Dues.sum (s := univ) fun k _ =>
    hw.telescope ht ψ l hl (M k) (N k) (e k) (f k)
      (fun i hi => hL i hi k) (fun i hi => hR i hi k)
      (fun i hi => he i hi k) (fun i hi => hf i hi k) (ep k) (fp k) (et k) (ft k)
  have b := flag_budget ψ M N ht hψ l hL hR mp np hM hN hp hmass
  rw [mul_assoc 2] at b
  rw [sum_comm (s:=l.toFinset),sum_comm (s:=l.toFinset)]
  exact h.increase b

#print axioms shifted_survive
#print axioms LocalCost.matching
end MIPStar.GapFormal.Signal
