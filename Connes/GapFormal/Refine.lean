import Connes.GapFormal.Conditional
import Connes.Dinur.BridgeJoin.Pair

/-! Dinur/paper/power.tex, lem:expose, "A map of effects" and "Branches".
One simultaneous decomposition for the coarse summaries and their fresh refinements. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Matrix Finset
open scoped MatrixOrder Kronecker
set_option maxHeartbeats 1200000

variable {X Y A ι : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype ι] [DecidableEq ι]

/-- A branch factor, its conditional counterpart, and measurements refining the former. Unlike
the affine sampling lift, the charge here is exactly the entropy difference (lem:expose). -/
structure Refined (E : X → Op ι) (e : X → A → Op ι) (w : Y → X → ℝ) where
  n : ℕ
  V : X → Matrix (Fin n) ι ℂ
  W : Y → Matrix (Fin n) ι ℂ
  P : X → Projectors A (Fin n)
  exact_gram : ∀ x, gram (V x) = E x
  cond_gram : ∀ y, gram (W y) = mix (w y) E
  refine : ∀ x a, (V x)ᴴ * (P x).E a * V x = e x a
  change : ∀ y, mix (w y) (fun x => gram (V x - W y)) ≤
    mix (w y) (fun x => entropy (E x)) - entropy (mix (w y) E)

/-- Realize all the effects on a finite space, including singular effects and zero means
(lem:expose). -/
theorem refine_branch [Nonempty A] (E : X → Op ι) (e : X → A → Op ι)
    (w : Y → X → ℝ) (hw : ∀ y x, 0 ≤ w y x) (hs : ∀ y, ∑ x, w y x = 1)
    (he : ∀ x a, 0 ≤ e x a) (ht : ∀ x, ∑ a, e x a = E x) :
    Nonempty (Refined E e w) := by
  have hE (x : X) : 0 ≤ E x := by
    rw [← ht]
    exact sum_nonneg fun _ _ => he _ _
  let D : X ⊕ Y → Op ι := Sum.elim E (fun y => mix (w y) E)
  have hD : ∀ i, 0 ≤ D i := by
    rintro (x | y)
    · exact hE x
    · exact mix_nn (hw y) E hE
  obtain ⟨Q⟩ := entropy_rule (BridgeLift.spectra D hD)
  let F := BridgeLift.matrixAt Q.toRule
  have hF : ∀ i, gram (F i) = D i := BridgeLift.matrixAt_gram Q.toRule
  obtain ⟨L⟩ := BridgePVM.dilation A ι (Fin Q.n × ι)
  choose P hP using fun x => L.refine (F (.inl x)) (e x) (he x)
    ((ht x).trans (hF (.inl x)).symm)
  refine ⟨⟨L.n, fun x => L.W * F (.inl x), fun y => L.W * F (.inr y),
    P, ?_, ?_, hP, ?_⟩⟩
  · intro x
    rw [gram_comp L.iso, hF]
    rfl
  · intro y
    rw [gram_comp L.iso, hF]
    rfl
  · intro y
    simp only [← Matrix.mul_sub, gram_comp L.iso]
    exact entropy_shift Q (.inr y) Sum.inl (w y) (hw y) (hs y) rfl

variable {B κ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype B] [Nonempty X] [Nonempty Y] (G : Game X Y A B)
  (ψ : ι × κ → ℂ) (M : X → Op ι) (N : Y → Op κ)

/-- Change in the left potential when one right question is replaced by its left partner
(lem:expose). -/
def leftCost : ℝ :=
  avg G (fun x y => pair ψ (entropy (M x)) (N y)) -
    avg G (fun _ y => pair ψ (entropy (mix (leftLaw G y) M)) (N y))

/-- Decrease in the right potential in the same transition (lem:expose). -/
def rightCost : ℝ :=
  avg G (fun x y => pair ψ (M x) (entropy (N y))) -
    avg G (fun x _ => pair ψ (M x) (entropy (mix (rightLaw G x) N)))

variable {e : X → A → Op ι} {f : Y → B → Op κ}

omit [Nonempty Y] [DecidableEq κ] in
/-- Bound the mean square change of the left purification by the left entropy cost (lem:expose). -/
lemma left_change (L : Refined M e (leftLaw G)) (hn : ∀ y, 0 ≤ N y) :
    avg G (fun x y => pair ψ (gram (L.V x - L.W y)) (N y)) ≤ leftCost G ψ M N := by
  unfold leftCost
  rw [← reaverage_left G (fun x y => pair ψ (gram (L.V x - L.W y)) (N y)),
    ← reaverage_left G (fun x y => pair ψ (entropy (M x)) (N y)), ← avg_sub]
  apply avg_mono
  intro x y
  simpa only [pair_sub_l, pair_mix_l] using pair_le_l ψ (L.change y) (hn y)

omit [Nonempty X] [DecidableEq ι] in
/-- Bound the mean square change of the right purification by the right entropy cost
(lem:expose). -/
lemma right_change (R : Refined N f (rightLaw G)) (hm : ∀ x, 0 ≤ M x) :
    avg G (fun x y => pair ψ (M x) (gram (R.V y - R.W x))) ≤ rightCost G ψ M N := by
  unfold rightCost
  rw [← reaverage_right G (fun x y => pair ψ (M x) (gram (R.V y - R.W x))),
    ← reaverage_right G (fun x y => pair ψ (M x) (entropy (N y))), ← avg_sub]
  apply avg_mono
  intro x y
  simpa only [pair_sub_r, pair_mix_r] using pair_le_r ψ (hm x) (R.change x)

#print axioms refine_branch
#print axioms left_change
#print axioms right_change
end MIPStar.GapFormal
