import Connes.GapFormal.Refinement
import Connes.GapFormal.Branch

/-! Dinur/paper/costexpose.tex, eq:expbudget. Apply the matrix bounds
against the untouched factor before adding the two changes. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Matrix Finset
open scoped MatrixOrder Kronecker
set_option maxHeartbeats 900000

variable {J : Type} {price : J → Penalty} {d i D d' i' D' : ℝ}

/-- The common charge pays the full and each requested joint estimate (eq:expbudget). -/
structure Cost (price : J → Penalty) (d i D : ℝ) : Prop where
  full : d ≤ D
  joint : ∀ k (l : ℝ), 0 ≤ l → (price k).fee * l ≤ 1 →
    (price k).b * d + l * i ≤ (price k).a * D

/-- Add two vector cost certificates with the same price family (eq:expbudget). -/
lemma Cost.add (h : Cost price d i D) (g : Cost price d' i' D') :
    Cost price (d + d') (i + i') (D + D') := by
  refine ⟨add_le_add h.full g.full,fun k l hl hf => ?_⟩
  rw [mul_add,mul_add,mul_add,add_add_add_comm]
  exact add_le_add (h.joint k l hl hf) (g.joint k l hl hf)

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {M : X → Op ι} {N : Y → Op κ} {e : X → A → Op ι} {f : Y → B → Op κ}
  {p : Y → X → ℝ} {q : X → Y → ℝ} (L : Refinement M e p price)
  (R : Refinement N f q price) (ψ : ι × κ → ℂ)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The state pairing is additive in the left operator (eq:expbudget). -/
lemma pair_add_left (a b : Op ι) (c : Op κ) : pair ψ (a+b) c = pair ψ a c + pair ψ b c := by
  rw [← sub_eq_iff_eq_add,← pair_sub_l,add_sub_cancel_right]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The state pairing is additive in the right operator (eq:expbudget). -/
lemma pair_add_right (a : Op ι) (b c : Op κ) : pair ψ a (b+c) = pair ψ a b + pair ψ a c := by
  rw [← sub_eq_iff_eq_add,← pair_sub_r,add_sub_cancel_right]

omit [Fintype Y] [DecidableEq κ] in
/-- Evaluate the left refinement cost against an untouched positive right effect (eq:expbudget). -/
lemma Refinement.left (x : X) (y : Y) {B : Op κ} (hb : 0 ≤ B) :
    Cost price (pair ψ (gram (L.V x - L.W y)) B)
      (pair ψ (gram ((L.P x).cut * (L.V x - L.W y))) B) (pair ψ (L.D x y) B) := by
  refine ⟨pair_le_l ψ (L.full x y) hb,fun k l hl hf => ?_⟩
  simpa only [pair_add_left,pair_smul_l] using pair_le_l ψ (L.joint x y k l hl hf) hb

omit [Fintype X] [DecidableEq ι] in
/-- Evaluate the right refinement cost against an untouched positive left effect (eq:expbudget). -/
lemma Refinement.right (x : X) (y : Y) {A : Op ι} (ha : 0 ≤ A) :
    Cost price (pair ψ A (gram (R.V y - R.W x)))
      (pair ψ A (gram ((R.P y).cut * (R.V y - R.W x)))) (pair ψ A (R.D y x)) := by
  refine ⟨pair_le_r ψ ha (R.full y x),fun k l hl hf => ?_⟩
  simpa only [pair_add_right,pair_smul_r] using pair_le_r ψ ha (R.joint y x k l hl hf)

variable [Nonempty X] [Nonempty Y] (G : Game X Y A B)

omit [Nonempty Y] [DecidableEq κ] in
/-- Averaging the left operator charge recovers the left entropy increase (eq:expbudget). -/
lemma left_mean (S : Refinement M e (leftLaw G) price) :
    avg G (fun x y => pair ψ (S.D x y) (N y)) = leftCost G ψ M N := by
  unfold leftCost
  rw [← reaverage_left G (fun x y => pair ψ (S.D x y) (N y)),
    ← reaverage_left G (fun x y => pair ψ (entropy (M x)) (N y)),← avg_sub]
  congr 1
  funext x y
  simpa only [pair_mix_l,pair_sub_l] using congrArg (fun D => pair ψ D (N y)) (S.mean y)

omit [Nonempty X] [DecidableEq ι] in
/-- Averaging the right operator charge recovers the right entropy increase (eq:expbudget). -/
lemma right_mean (S : Refinement N f (rightLaw G) price) :
    avg G (fun x y => pair ψ (M x) (S.D y x)) = rightCost G ψ M N := by
  unfold rightCost
  rw [← reaverage_right G (fun x y => pair ψ (M x) (S.D y x)),
    ← reaverage_right G (fun x y => pair ψ (M x) (entropy (N y))),← avg_sub]
  congr 1
  funext x y
  simpa only [pair_mix_r,pair_sub_r] using congrArg (fun D => pair ψ (M x) D) (S.mean x)

#print axioms Refinement.left
#print axioms Refinement.right
#print axioms left_mean
#print axioms right_mean
end MIPStar.GapFormal.Image
