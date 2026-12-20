import Connes.GapFormal.Refine
import Connes.GapFormal.Transfer

/-! Dinur/paper/power.tex, lem:expose. The one-coordinate inequality at a fixed common
flag and a fixed matched summary. Both local measurements can act on all coordinates. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Matrix Finset
open scoped MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

/-- The fresh rejection mass in a branch with refined submeasurements (lem:expose). -/
def fresh (G : Game X Y A B) (ψ : ι × κ → ℂ) (e : X → A → Op ι) (f : Y → B → Op κ) :=
  avg G fun x y => ∑ a, ∑ b, if G.V x y a b then 0 else pair ψ (e x a) (f y b)

/-- One branch, without a normalization assumption on either submeasurement. The mean laws on
opposite sides are different and use the original question distribution (lem:expose). -/
theorem branch_bound {G : Game X Y A B} {ρ δ a : ℝ} (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (ψ : ι × κ → ℂ) (M : X → Op ι) (N : Y → Op κ)
    (e : X → A → Op ι) (f : Y → B → Op κ)
    (he : ∀ x i, 0 ≤ e x i) (hf : ∀ y j, 0 ≤ f y j)
    (hM : ∀ x, ∑ i, e x i = M x) (hN : ∀ y, ∑ j, f y j = N y) :
    (1-ρ) * (a*(1-a)*δ * avg G (fun x y => pair ψ (M x) (N y)) -
      (1-a)*fresh G ψ e f) ≤ a * (leftCost G ψ M N + rightCost G ψ M N) := by
  have hm (x : X) : 0 ≤ M x := (sum_nonneg fun i _ => he x i).trans_eq (hM x)
  have hn (y : Y) : 0 ≤ N y := (sum_nonneg fun j _ => hf y j).trans_eq (hN y)
  obtain ⟨L⟩ := refine_branch M e (leftLaw G) (left_nn G) (fun _ => posterior_total _) he hM
  obtain ⟨R⟩ := refine_branch N f (rightLaw G) (right_nn G) (fun _ => posterior_total _) hf hN
  let z := fun x y => (L.V x ⊗ₖ R.V y) *ᵥ ψ
  let u := fun x => (L.V x ⊗ₖ R.W x) *ᵥ ψ
  let v := fun y => (L.W y ⊗ₖ R.V y) *ᵥ ψ
  have h := transfer ht hq hd mc hr hu ha hb L.P R.P z u v
  have hz (x : X) (y : Y) : BridgeJoin.sq (z x y) = pair ψ (M x) (N y) := by
    unfold z
    rw [sq_factor, L.exact_gram, R.exact_gram]
  have hu' (x : X) (y : Y) :
      BridgeJoin.sq (z x y - u x) = pair ψ (M x) (gram (R.V y - R.W x)) := by
    unfold z u
    rw [← Matrix.sub_mulVec, ← tensor_sub_r, sq_factor, L.exact_gram]
  have hv' (x : X) (y : Y) :
      BridgeJoin.sq (z x y - v y) = pair ψ (gram (L.V x - L.W y)) (N y) := by
    unfold z v
    rw [← Matrix.sub_mulVec, ← tensor_sub_l, sq_factor, R.exact_gram]
  have hl : avg G (fun x y => event (z x y) (L.P x) (R.P y) (reject G x y)) =
      fresh G ψ e f := by
    unfold fresh event reject z
    have inv (b : Bool) (r : ℝ) : (if !b then r else 0) = (if b then 0 else r) := by
      cases b <;> rfl
    simp only [pair_factor, L.refine, R.refine, inv]
  rw [hl] at h
  simp only [hz, hu', hv'] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (left_change G ψ M N L hn) (right_change G ψ M N R hm)) ha.le)

#print axioms branch_bound
end MIPStar.GapFormal
