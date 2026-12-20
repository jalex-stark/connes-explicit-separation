import LeanMipstar.ParRep.Pow

/-!
# The anchoring transformation

Bavarian–Vidick–Yuen, "Anchored parallel repetition for nonlocal games", Definition `def:anchor_basic`
(line 243) and the lemma at line 249.

* `Game.anchor G α`: the `α`-anchored game `G_⊥`. Questions are `Option X`, `Option Y`, with
  `none` the anchor symbol `⊥`.
* `Game.IsAnchored`: the properties of the question distribution and the predicate of an
  anchored game used in Section 3 of the paper (`Game.anchor_isAnchored`).
* `Game.winProb_anchor`: for every correlation, the winning probability in `G_⊥` is
  `1 - (1 - α)² (1 - p)` with `p` the winning probability of the restricted correlation in `G`.
* `Game.qValue_anchor`, `Game.cValue_anchor`: the lemma at line 249,
  `ω*(G_⊥) = 1 - (1 - α)² (1 - ω*(G))`, and the same for the classical value.
* `Game.entReq_anchor`: the same relation for the entanglement requirement (not in the paper;
  it follows from the same proof).
-/

open scoped Kronecker ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MIPStar

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace Game

/-- The `α`-anchored game `G_⊥` (BVY, `def:anchor_basic`, line 243). The referee samples
`(x, y) ∼ μ` and independently replaces each of `x`, `y` by the anchor `⊥` (here `none`) with
probability `α`; if either question is `⊥` the referee accepts, otherwise it checks `V`.

Modelling: weights are kept unnormalised, `w'(x, y) = (1-α)² w(x, y)`,
`w'(⊥, y) = α(1-α) ∑ₓ w(x, y)`, `w'(x, ⊥) = α(1-α) ∑_y w(x, y)`, `w'(⊥, ⊥) = α² ∑ w`, so that
`G_⊥` has the same total weight as `G` (`Game.total_anchor`) and its normalised question
distribution is exactly the paper's whenever `G.total ≠ 0`. The paper takes `0 < α ≤ 1`; the
definition makes sense for `α ∈ [0, 1]`, which is the type of `α` here. -/
noncomputable def anchor (G : Game X Y A B) (α : unitInterval) :
    Game (Option X) (Option Y) A B where
  w
    | some x, some y => (1 - (α : ℝ)) ^ 2 * G.w x y
    | none, some y => α * (1 - α) * ∑ x, G.w x y
    | some x, none => α * (1 - α) * ∑ y, G.w x y
    | none, none => (α : ℝ) ^ 2 * G.total
  w_nonneg x y := by
    have h0 : (0 : ℝ) ≤ α := α.2.1
    have h1 : (0 : ℝ) ≤ 1 - α := sub_nonneg.mpr α.2.2
    rcases x with _ | x <;> rcases y with _ | y
    · exact mul_nonneg (sq_nonneg _) G.total_nonneg
    · exact mul_nonneg (mul_nonneg h0 h1) (Finset.sum_nonneg fun _ _ => G.w_nonneg _ _)
    · exact mul_nonneg (mul_nonneg h0 h1) (Finset.sum_nonneg fun _ _ => G.w_nonneg _ _)
    · exact mul_nonneg (sq_nonneg _) (G.w_nonneg _ _)
  V
    | some x, some y, a, b => G.V x y a b
    | _, _, _, _ => true

variable (G : Game X Y A B) (α : unitInterval)

@[simp] theorem anchor_w_some_some (x : X) (y : Y) :
    (G.anchor α).w (some x) (some y) = (1 - (α : ℝ)) ^ 2 * G.w x y := rfl
@[simp] theorem anchor_w_none_some (y : Y) :
    (G.anchor α).w none (some y) = α * (1 - α) * ∑ x, G.w x y := rfl
@[simp] theorem anchor_w_some_none (x : X) :
    (G.anchor α).w (some x) none = α * (1 - α) * ∑ y, G.w x y := rfl
@[simp] theorem anchor_w_none_none : (G.anchor α).w none none = (α : ℝ) ^ 2 * G.total := rfl
@[simp] theorem anchor_V_some_some (x : X) (y : Y) (a : A) (b : B) :
    (G.anchor α).V (some x) (some y) a b = G.V x y a b := rfl
@[simp] theorem anchor_V_none_left (y : Option Y) (a : A) (b : B) :
    (G.anchor α).V none y a b = true := by cases y <;> rfl
@[simp] theorem anchor_V_none_right (x : Option X) (a : A) (b : B) :
    (G.anchor α).V x none a b = true := by cases x <;> rfl

/-- Anchoring preserves the total weight. -/
theorem total_anchor : (G.anchor α).total = G.total := by
  have hc : ∑ y, ∑ x, G.w x y = G.total := Finset.sum_comm
  have hs : ∑ x, ∑ y, G.w x y = G.total := rfl
  show ∑ x, ∑ y, (G.anchor α).w x y = _
  simp only [Fintype.sum_option, anchor_w_none_none, anchor_w_none_some,
    anchor_w_some_none, anchor_w_some_some, Finset.sum_add_distrib, ← Finset.mul_sum, hc, hs]
  ring

/-- The defining properties of an `α`-anchored game with anchors `x₀`, `y₀` (BVY, line 243 and
their use in Section 3, e.g. line 601): `μ(x₀, y) = α μ_Y(y)`, `μ(x, y₀) = α μ_X(x)`, and every
answer wins on a question pair containing an anchor. -/
structure IsAnchored (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) : Prop where
  total_ne : G.total ≠ 0
  μ_left : ∀ y, G.μ x₀ y = α * ∑ x, G.μ x y
  μ_right : ∀ x, G.μ x y₀ = α * ∑ y, G.μ x y
  V_left : ∀ y a b, G.V x₀ y a b = true
  V_right : ∀ x a b, G.V x y₀ a b = true

/-- `G_⊥` is anchored at `(⊥, ⊥)`. -/
theorem anchor_isAnchored (hT : G.total ≠ 0) : (G.anchor α).IsAnchored α none none := by
  have hT' : (G.anchor α).total ≠ 0 := by rwa [total_anchor]
  have hc : ∑ y, ∑ x, G.w x y = ∑ x, ∑ y, G.w x y := Finset.sum_comm
  refine ⟨hT', fun y => ?_, fun x => ?_, fun _ _ _ => rfl, fun x a b => by cases x <;> rfl⟩
  · simp only [μ, total_anchor, Fintype.sum_option]
    rcases y with _ | y
    · simp only [anchor_w_none_none, anchor_w_some_none]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      simp only [total]
      field_simp
      ring
    · simp only [anchor_w_none_some, anchor_w_some_some]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      field_simp
      ring
  · simp only [μ, total_anchor, Fintype.sum_option]
    rcases x with _ | x
    · simp only [anchor_w_none_none, anchor_w_none_some]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      simp only [total]
      field_simp
      simp only [hc]
      ring
    · simp only [anchor_w_some_none, anchor_w_some_some]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      field_simp
      ring

/-- The restriction of a correlation for `G_⊥` to the non-anchor questions. -/
def restrictCorr (p : Corr (Option X) (Option Y) A B) : Corr X Y A B :=
  fun x y a b => p (some x) (some y) a b

/-- The winning probability in `G_⊥` (proof of the lemma at line 249):
`1 - (1-α)² (1 - p)`, where `p` is the winning probability in `G` of the restricted
correlation. -/
theorem winProb_anchor (hT : G.total ≠ 0) {p : Corr (Option X) (Option Y) A B}
    (hp : p.IsProb) :
    (G.anchor α).winProb p = 1 - (1 - (α : ℝ)) ^ 2 * (1 - G.winProb (restrictCorr p)) := by
  have hS : ∀ (x : Option X) (y : Option Y), (x = none ∨ y = none) →
      (∑ a, ∑ b, if (G.anchor α).V x y a b then p x y a b else 0) = 1 := by
    rintro x y (rfl | rfl)
    · simp only [anchor_V_none_left, if_true]; exact hp.sum_eq_one _ _
    · simp only [anchor_V_none_right, if_true]; exact hp.sum_eq_one _ _
  simp only [winProb, Fintype.sum_option]
  rw [hS none none (Or.inl rfl)]
  simp_rw [hS none (some _) (Or.inl rfl), hS (some _) none (Or.inr rfl)]
  simp only [μ, total_anchor, anchor_w_none_none, anchor_w_none_some, anchor_w_some_none,
    anchor_w_some_some, anchor_V_some_some, restrictCorr, mul_one]
  have hc : ∑ y, ∑ x, G.w x y = G.total := Finset.sum_comm
  have hs : ∑ x, ∑ y, G.w x y = G.total := rfl
  have hW : ∀ f : X → Y → ℝ, ∑ x, ∑ y, (1 - (α : ℝ)) ^ 2 * G.w x y / G.total * f x y =
      (1 - (α : ℝ)) ^ 2 * ∑ x, ∑ y, G.w x y / G.total * f x y := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.mul_sum, hc, hs, hW]
  simp only [mul_div_assoc, div_self hT]
  ring

/-! ### Strategies for `G` and `G_⊥` -/

/-- The POVM on `ℂ^ι` that always answers `a₀`. -/
noncomputable def _root_.MIPStar.POVM.constOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] (a₀ : A) : POVM A ι where
  E a := if a = a₀ then 1 else 0
  posSemidef a := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  sum_eq_one := by simp

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- A strategy for `G_⊥` restricted to the non-anchor questions: a strategy for `G` of the same
dimension (proof of the lemma at line 249). -/
def _root_.MIPStar.QStrategy.restrict (S : QStrategy (Option X) (Option Y) A B ιA ιB) :
    QStrategy X Y A B ιA ιB where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := S.alice (some x)
  bob y := S.bob (some y)

/-- A strategy for `G` extended to `G_⊥` by answering fixed `a₀`, `b₀` on the anchor (proof of
the lemma at line 249). -/
noncomputable def _root_.MIPStar.QStrategy.anchorExt [DecidableEq A] [DecidableEq B]
    (S : QStrategy X Y A B ιA ιB) (a₀ : A) (b₀ : B) :
    QStrategy (Option X) (Option Y) A B ιA ιB where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := x.elim (POVM.constOn a₀) S.alice
  bob y := y.elim (POVM.constOn b₀) S.bob

theorem _root_.MIPStar.QStrategy.restrictCorr_corr
    (S : QStrategy (Option X) (Option Y) A B ιA ιB) :
    restrictCorr S.corr = S.restrict.corr := rfl

theorem _root_.MIPStar.QStrategy.restrict_anchorExt [DecidableEq A] [DecidableEq B]
    (S : QStrategy X Y A B ιA ιB) (a₀ : A) (b₀ : B) :
    restrictCorr (S.anchorExt a₀ b₀).corr = S.corr := rfl

/-- The affine map `v ↦ 1 - (1-α)² (1 - v)`. -/
theorem anchor_affine_mono {u v : ℝ} (h : u ≤ v) :
    1 - (1 - (α : ℝ)) ^ 2 * (1 - u) ≤ 1 - (1 - (α : ℝ)) ^ 2 * (1 - v) := by
  nlinarith [sq_nonneg (1 - (α : ℝ))]

theorem anchor_affine_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ 1 - (1 - (α : ℝ)) ^ 2 * (1 - v) := by
  have h0 : (0 : ℝ) ≤ α := α.2.1
  have h1 : (α : ℝ) ≤ 1 := α.2.2
  have : (1 - (α : ℝ)) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (1 - (α : ℝ))]

theorem qVals_bddAbove {X' Y' : Type*} [Fintype X'] [Fintype Y'] (G' : Game X' Y' A B) :
    BddAbove {v | ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
      (_ : DecidableEq ιB) (S : QStrategy X' Y' A B ιA ιB), G'.winProb S.corr = v} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨_, _, _, _, _, _, S, rfl⟩
  exact G'.winProb_le_one S.corr_isProb

theorem cVals_bddAbove {X' Y' : Type*} [Fintype X'] [Fintype Y'] (G' : Game X' Y' A B) :
    BddAbove {v | ∃ (f : X' → A) (g : Y' → B), G'.winProb (detCorr f g) = v} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, g, rfl⟩
  exact G'.winProb_le_one (detCorr_isProb f g)

/-- An abstract form of the two-sided argument of the lemma at line 249: if every value `u` of
the anchored game is `f(v)` for some value `v ≤ V` of the original, and every value `v` of the
original gives a value `f(v)` of the anchored game, then the suprema are related by `f`. -/
theorem sSup_anchor_aux {Sa So : Set ℝ} (hSo : BddAbove So) (hSa : BddAbove Sa)
    (hne : So.Nonempty)
    (h1 : ∀ u ∈ Sa, ∃ v ∈ So, u = 1 - (1 - (α : ℝ)) ^ 2 * (1 - v))
    (h2 : ∀ v ∈ So, 1 - (1 - (α : ℝ)) ^ 2 * (1 - v) ∈ Sa) :
    sSup Sa = 1 - (1 - (α : ℝ)) ^ 2 * (1 - sSup So) := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hk0 : 0 ≤ (1 - (α : ℝ)) ^ 2 := sq_nonneg _
  have hSa_ne : Sa.Nonempty := ⟨_, h2 v₀ hv₀⟩
  apply le_antisymm
  · refine csSup_le hSa_ne fun u hu => ?_
    obtain ⟨v, hv, rfl⟩ := h1 u hu
    exact anchor_affine_mono α (le_csSup hSo hv)
  · rcases hk0.lt_or_eq with hk | hk
    · have : sSup So ≤ (sSup Sa - (1 - (1 - (α : ℝ)) ^ 2)) / (1 - (α : ℝ)) ^ 2 := by
        refine csSup_le ⟨v₀, hv₀⟩ fun v hv => ?_
        rw [le_div_iff₀ hk]
        have := le_csSup hSa (h2 v hv)
        linarith
      rw [le_div_iff₀ hk] at this
      linarith
    · rw [← hk]
      have := le_csSup hSa (h2 v₀ hv₀)
      rw [← hk] at this
      simpa using this

/-- BVY, lemma at line 249: `ω*(G_⊥) = 1 - (1-α)² (1 - ω*(G))`. The paper states it for
`0 < α < 1` and implicitly assumes a probability distribution and nonempty answer sets; here
`α ∈ [0, 1]` and the implicit assumptions are the hypotheses `G.total ≠ 0`, `Nonempty A`,
`Nonempty B` (without them the identity fails: e.g. with `A` empty both values are `0`). -/
theorem qValue_anchor (hT : G.total ≠ 0) [Nonempty A] [Nonempty B] :
    (G.anchor α).qValue = 1 - (1 - (α : ℝ)) ^ 2 * (1 - G.qValue) := by
  classical
  exact sSup_anchor_aux α (qVals_bddAbove G) (qVals_bddAbove _)
    ⟨_, Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      QStrategy.ofDet (fun _ => Classical.arbitrary A) (fun _ => Classical.arbitrary B), rfl⟩
    (by
      rintro _ ⟨ιA, ιB, i1, i2, i3, i4, S, rfl⟩
      exact ⟨_, ⟨ιA, ιB, i1, i2, i3, i4, S.restrict, rfl⟩,
        by rw [winProb_anchor G α hT S.corr_isProb]; rfl⟩)
    (by
      rintro _ ⟨ιA, ιB, i1, i2, i3, i4, S, rfl⟩
      refine ⟨ιA, ιB, i1, i2, i3, i4,
        S.anchorExt (Classical.arbitrary A) (Classical.arbitrary B), ?_⟩
      rw [winProb_anchor G α hT (QStrategy.corr_isProb _), QStrategy.restrict_anchorExt])

/-- BVY, lemma at line 249, classical value: `ω(G_⊥) = 1 - (1-α)² (1 - ω(G))`. -/
theorem cValue_anchor (hT : G.total ≠ 0) [Nonempty A] [Nonempty B] :
    (G.anchor α).cValue = 1 - (1 - (α : ℝ)) ^ 2 * (1 - G.cValue) := by
  classical
  exact sSup_anchor_aux α (cVals_bddAbove G) (cVals_bddAbove _)
    ⟨_, fun _ => Classical.arbitrary A, fun _ => Classical.arbitrary B, rfl⟩
    (by
      rintro _ ⟨f, g, rfl⟩
      exact ⟨_, ⟨fun x => f (some x), fun y => g (some y), rfl⟩,
        by rw [winProb_anchor G α hT (detCorr_isProb _ _)]; rfl⟩)
    (by
      rintro _ ⟨f, g, rfl⟩
      refine ⟨fun x => x.elim (Classical.arbitrary A) f,
        fun y => y.elim (Classical.arbitrary B) g, ?_⟩
      rw [winProb_anchor G α hT (detCorr_isProb _ _)]
      rfl)

/-- The remark after the lemma at line 249: for `α < 1`, `ω*(G_⊥) = 1 ↔ ω*(G) = 1`. -/
theorem qValue_anchor_eq_one_iff (hT : G.total ≠ 0) [Nonempty A] [Nonempty B]
    (hα : (α : ℝ) < 1) : (G.anchor α).qValue = 1 ↔ G.qValue = 1 := by
  rw [qValue_anchor G α hT]
  have hk : 0 < (1 - (α : ℝ)) ^ 2 := pow_pos (by linarith) 2
  constructor
  · intro h
    have : (1 - (α : ℝ)) ^ 2 * (1 - G.qValue) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hk.ne'
    · linarith
  · intro h; rw [h]; ring

/-- The entanglement requirement is related in the same way (not stated in the paper; the proof
of the lemma at line 249 maps strategies of each local dimension to strategies of the same
local dimensions): for `α < 1`, `𝓔(G_⊥, 1 - (1-α)²(1-p)) = 𝓔(G, p)`. -/
theorem entReq_anchor (hT : G.total ≠ 0) [Nonempty A] [Nonempty B] (hα : (α : ℝ) < 1)
    (p : ℝ) : (G.anchor α).entReq (1 - (1 - (α : ℝ)) ^ 2 * (1 - p)) = G.entReq p := by
  classical
  have hk : 0 < (1 - (α : ℝ)) ^ 2 := pow_pos (by linarith) 2
  have key : ∀ d, (∃ v ∈ (G.anchor α).qWinSet d, 1 - (1 - (α : ℝ)) ^ 2 * (1 - p) ≤ v) ↔
      (∃ v ∈ G.qWinSet d, p ≤ v) := by
    intro d
    constructor
    · rintro ⟨_, ⟨ιA, ιB, i1, i2, i3, i4, S, hA, hB, rfl⟩, hv⟩
      refine ⟨_, ⟨ιA, ιB, i1, i2, i3, i4, S.restrict, hA, hB, rfl⟩, ?_⟩
      rw [winProb_anchor G α hT S.corr_isProb] at hv
      have : (1 - (α : ℝ)) ^ 2 * (1 - G.winProb S.restrict.corr) ≤
          (1 - (α : ℝ)) ^ 2 * (1 - p) := by
        rw [QStrategy.restrictCorr_corr] at hv; linarith
      have := le_of_mul_le_mul_left this hk
      linarith
    · rintro ⟨_, ⟨ιA, ιB, i1, i2, i3, i4, S, hA, hB, rfl⟩, hv⟩
      refine ⟨_, ⟨ιA, ιB, i1, i2, i3, i4,
        S.anchorExt (Classical.arbitrary A) (Classical.arbitrary B), hA, hB, rfl⟩, ?_⟩
      rw [winProb_anchor G α hT (QStrategy.corr_isProb _), QStrategy.restrict_anchorExt]
      exact anchor_affine_mono α hv
  simp only [entReq, key]

end Game

end MIPStar
