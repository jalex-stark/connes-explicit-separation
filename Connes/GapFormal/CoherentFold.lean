import Connes.GapFormal.PolarCosts
import Connes.GapFormal.Surviving

/-! Dinur/paper/costcoherent.tex and costpacked.tex.
Average the second Cauchy factor on the product of the two indices. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)

omit [DecidableEq P] in
/-- A pinched matrix commutes with its coarse outcome cuts (sec:coherent). -/
lemma coarse_fix (l : P → A) (a : A) :
    tile C l (pinch C X) a = pinch C X*(coarse C l).E a := by
  rw [tile,coarse_pinch,pinch,Matrix.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_assoc _ (C.E p) ((coarse C l).E a),fine_coarse]
  split <;> simp

/-- Sandwiched off-diagonal part of a test in the given coarse block (sec:coherent). -/
def second (X : Op ι) (C : Projectors P ι) (h : 0 ≤ X) (l : P → A) (R : A → Op ι) (a : A) :=
  sandwich h (tile C l (off C (R a)) a)

omit [DecidableEq P] in
/-- Split the second-factor energy into a pinched term and an off-diagonal remainder
(sec:coherent). -/
theorem second_sum (h : 0 ≤ X) (l : P → A) (R : A → Op ι) (hr : ∀ a, Orth (R a)) :
    ∑ a, sqF (second X C h l R a) ≤
      2*(∑ a, sqF (tile C l (off C (R a)*pinch C X) a))+
      2*(∑ a, sqF (tile C l (off C X) a)) := by
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun a _ => second_cost C h (hr a) (orth (coarse C l) a)
    (coarse_fix C X l a)

/-- Full matrices may depend on both indices. Only the correction projection R and the incoming
vector are fixed before exposing the hash (sec:coherent). -/
theorem second_mean (h : 0 ≤ X) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) :
    (μ.product ν).E (fun z => ∑ a : A × B, sqF
      (second X C h (jointLabel f g z) (fun a => R z.1 a.1) a)) ≤ 4*(χ*δ)*sqF X := by
  have he := (μ.product ν).mono fun z =>
    second_sum C X h (jointLabel f g z) (fun a => R z.1 a.1) (fun a => hr z.1 a.1)
  rw [Draw.add,Draw.scale,Draw.scale] at he
  linarith only [he,hg.diagonal C X hc hd e,
    (hf.product hg hc).omitted C X (mul_nonneg hc hd)]

#print axioms second_mean
end MIPStar.GapFormal.HS
