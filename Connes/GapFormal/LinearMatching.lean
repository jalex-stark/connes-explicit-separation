import Connes.GapFormal.LinearFlags
import Connes.GapFormal.MaskBudget

/-! Dinur/paper/costrest.tex eq:inspect. The accepting comparison at the
inspected positions is a tuple equality. Group by that tuple and the
one fresh answer, preserving the entire linear payment. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {K : Type} [Fintype K]

section
variable {O P : Type} [Fintype O] [Fintype P] [DecidableEq K]
  [DecidableEq A] [DecidableEq B]

/-- Pair an answer table with a real payoff function (eq:inspect). -/
private def applyPay (k : A → B → ℝ) (f : A → B → ℝ) := ∑ a, ∑ b, k a b*f a b

omit [DecidableEq A] [DecidableEq B] in
/-- Interchange the payoff evaluation and a finite sum (eq:inspect). -/
private lemma through {D : Type} [Fintype D] (k : A → B → ℝ) (f : D → A → B → ℝ) :
    applyPay k (fun a b => ∑ d, f d a b) = ∑ d, applyPay k (f d) := by
  simp only [applyPay,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The payoff of an enabled point mass is its weight times the selected entry (eq:inspect). -/
private lemma atom (k : A → B → ℝ) (p : Prop) [Decidable p] (u : A) (v : B) (h : ℝ) :
    applyPay k (fun a b => if p ∧ u=a ∧ v=b then h else 0) = if p then k u v*h else 0 := by
  by_cases hp : p
  · simp [applyPay,hp,ite_and]
  · simp [applyPay,hp]

omit [Fintype X] [Fintype Y] [DecidableEq ι] [DecidableEq κ] in
/-- Sum over a shared label to select exactly the pairs passing the comparison (eq:inspect). -/
theorem regroup (ψ : ι × κ → ℂ) (E : O → Op ι) (F : P → Op κ)
    (s : O → K) (t : P → K) (f : O → A) (g : P → B) (k : A → B → ℝ) :
    (∑ c, ∑ a, ∑ b, k a b * pair ψ
      (BridgeJoin.group E (fun u => (s u,f u)) (c,a))
      (BridgeJoin.group F (fun v => (t v,g v)) (c,b))) =
    ∑ u, ∑ v, if s u = t v then k (f u) (g v)*pair ψ (E u) (F v) else 0 := by
  let r c a b := pair ψ (BridgeJoin.group E (fun u => (s u,f u)) (c,a))
    (BridgeJoin.group F (fun v => (t v,g v)) (c,b))
  change (∑ c, applyPay k (r c)) = _
  rw [← through]
  simp only [r,BridgeJoin.group_answers,through,atom]

end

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
    {p m : ℝ} (hp : 0 < p) (hm : ∑ c, joint G ψ (M c) (N c) = m) :
    (∑ i ∈ l.toFinset, ∑ c, valueAt G k ψ i (e c i) (f c i)) ≤ t * budget p m := by
  have h := sum_le_sum (s := univ) fun c _ =>
    hw.telescope ht ψ l hl (M c) (N c) (e c) (f c)
      (fun i hi => hL i hi c) (fun i hi => hR i hi c)
      (fun i hi => he i hi c) (fun i hi => hf i hi c) (ep c) (fp c) (et c) (ft c)
  rw [sum_comm (t := l.toFinset),← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (tangent_flags ψ M N ht hψ l hL hR mp np hM hN hp hm) hn)

#print axioms regroup
#print axioms UnitCost.matching
end MIPStar.GapFormal.ScalePrice
