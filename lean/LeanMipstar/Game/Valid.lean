import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Game.Basic
import LeanMipstar.Statement

/-!
# Degenerate games are harmless

The trusted base allows games with total weight zero or with an empty answer set; all their
values are `0` by Lean's conventions. We show this convention does not affect the headline
statements: both are equivalent to their versions restricted to valid games.
-/

namespace MIPStar

section GameLevel

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace Game

variable (G : Game X Y A B)

/-- A game is degenerate when its total weight is zero or an answer set is empty. -/
def IsDegenerate : Prop := G.total = 0 ∨ IsEmpty A ∨ IsEmpty B

omit [Fintype A] [Fintype B] in
/-- If the total weight is zero, the question distribution vanishes. -/
theorem μ_eq_zero_of_total_eq_zero (h : G.total = 0) (x : X) (y : Y) : G.μ x y = 0 := by
  simp [μ, h]

/-- In a degenerate game every correlation wins with probability `0`. -/
theorem winProb_eq_zero_of_isDegenerate (h : G.IsDegenerate) (p : Corr X Y A B) :
    G.winProb p = 0 := by
  rcases h with h | h | h
  · simp [winProb, G.μ_eq_zero_of_total_eq_zero h]
  · simp [winProb]
  · simp [winProb]

/-- The classical value of a degenerate game is `0`. -/
theorem cValue_eq_zero_of_isDegenerate (h : G.IsDegenerate) : G.cValue = 0 :=
  le_antisymm (G.cValue_le le_rfl fun _ _ => (G.winProb_eq_zero_of_isDegenerate h _).le)
    G.cValue_nonneg

/-- The entangled value of a degenerate game is `0`. -/
theorem qValue_eq_zero_of_isDegenerate (h : G.IsDegenerate) : G.qValue = 0 :=
  le_antisymm (G.qValue_le le_rfl fun _ _ _ _ _ _ _ =>
    (G.winProb_eq_zero_of_isDegenerate h _).le) G.qValue_nonneg

/-- The commuting-operator value of a degenerate game is `0`. -/
theorem coValue_eq_zero_of_isDegenerate (h : G.IsDegenerate) : G.coValue = 0 :=
  le_antisymm (G.coValue_le le_rfl fun _ _ _ _ _ =>
    (G.winProb_eq_zero_of_isDegenerate h _).le) G.coValue_nonneg

end Game

end GameLevel

namespace CGame

/-- A finite game description is valid when some in-range question pair has positive weight and
both answer sets are nonempty. -/
def IsValid (C : CGame) : Prop := 0 < C.toGame.total ∧ 0 < C.nA ∧ 0 < C.nB

/-- An invalid description describes a degenerate game. -/
theorem isDegenerate_of_not_isValid {C : CGame} (h : ¬C.IsValid) : C.toGame.IsDegenerate := by
  unfold IsValid at h
  rcases lt_or_eq_of_le C.toGame.total_nonneg with ht | ht
  · right
    by_cases hA : 0 < C.nA
    · right
      have : C.nB = 0 := by
        by_contra hB
        exact h ⟨ht, hA, Nat.pos_of_ne_zero hB⟩
      rw [this]; infer_instance
    · left
      have : C.nA = 0 := by omega
      rw [this]; infer_instance
  · exact Or.inl ht.symm

/-- The classical value of an invalid description is `0`. -/
theorem cValue_eq_zero_of_not_isValid {C : CGame} (h : ¬C.IsValid) : C.cValue = 0 :=
  C.toGame.cValue_eq_zero_of_isDegenerate (isDegenerate_of_not_isValid h)

/-- The entangled value of an invalid description is `0`. -/
theorem qValue_eq_zero_of_not_isValid {C : CGame} (h : ¬C.IsValid) : C.qValue = 0 :=
  C.toGame.qValue_eq_zero_of_isDegenerate (isDegenerate_of_not_isValid h)

/-- The commuting-operator value of an invalid description is `0`. -/
theorem coValue_eq_zero_of_not_isValid {C : CGame} (h : ¬C.IsValid) : C.coValue = 0 :=
  C.toGame.coValue_eq_zero_of_isDegenerate (isDegenerate_of_not_isValid h)

/-- The in-range total weight, computed by a fold over the weight list. -/
def inRangeWeight (C : CGame) : ℕ :=
  C.weights.foldr (fun e s => if e.1 < C.nX ∧ e.2.1 < C.nY then e.2.2 + s else s) 0

private theorem foldr_eq (nX nY : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    l.foldr (fun e s => if e.1 < nX ∧ e.2.1 < nY then e.2.2 + s else s) 0 =
      ((l.filter fun e => e.1 < nX ∧ e.2.1 < nY).map fun e => e.2.2).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldr_cons, ih]
    by_cases h1 : e.1 < nX <;> by_cases h2 : e.2.1 < nY <;> simp [h1, h2]

/-- The in-range weight is the sum of `k` over the entries `(x, y, k)` with `x < nX`, `y < nY`. -/
theorem inRangeWeight_eq (C : CGame) : C.inRangeWeight =
    ((C.weights.filter fun e => e.1 < C.nX ∧ e.2.1 < C.nY).map fun e => e.2.2).sum :=
  foldr_eq _ _ _

private theorem sum_fin_ite (n a c : ℕ) :
    ∑ x : Fin n, (if a = (x : ℕ) then c else 0) = if a < n then c else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if a = x then c else 0) n]
  simp [Finset.sum_ite_eq]

private theorem sum_weight_aux (nX nY : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    ∑ x : Fin nX, ∑ y : Fin nY,
      ((l.filter fun e => e.1 = (x : ℕ) ∧ e.2.1 = (y : ℕ)).map fun e => e.2.2).sum =
      l.foldr (fun e s => if e.1 < nX ∧ e.2.1 < nY then e.2.2 + s else s) 0 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have key : ∀ x y : ℕ,
        (((e :: l).filter fun e => e.1 = x ∧ e.2.1 = y).map fun e => e.2.2).sum =
          (if e.1 = x then e.2.2 else 0) * (if e.2.1 = y then 1 else 0) +
            ((l.filter fun e => e.1 = x ∧ e.2.1 = y).map fun e => e.2.2).sum := by
      intro x y
      rw [List.filter_cons]
      by_cases h1 : e.1 = x <;> by_cases h2 : e.2.1 = y <;> simp [h1, h2]
    simp only [key, Finset.sum_add_distrib, ih, List.foldr_cons, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_fin_ite]
    by_cases h1 : e.1 < nX <;> by_cases h2 : e.2.1 < nY <;> simp [h1, h2]

/-- The total weight of the described game is the in-range weight. -/
theorem toGame_total (C : CGame) : C.toGame.total = (C.inRangeWeight : ℝ) := by
  rw [inRangeWeight, ← sum_weight_aux]
  simp only [Game.total, toGame, weight]
  push_cast
  rfl

/-- Validity in terms of natural numbers. -/
theorem isValid_iff (C : CGame) :
    C.IsValid ↔ 0 < C.inRangeWeight ∧ 0 < C.nA ∧ 0 < C.nB := by
  rw [IsValid, toGame_total, Nat.cast_pos]

instance (C : CGame) : Decidable C.IsValid := decidable_of_iff _ C.isValid_iff.symm

/-- The Boolean validity test. It is a semantic test, not an input validator: it accepts
descriptions with out-of-range or repeated list entries and games with no winning tuple, as long
as some in-range question pair has positive weight and both answer sets are nonempty. -/
def validB (C : CGame) : Bool := decide C.IsValid

private theorem primrec_equivProd :
    Primrec (fun C : CGame =>
      (CGame.equivProd C : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ))) :=
  @Primrec.of_equiv _ _ CGame CGame.equivProd

private theorem primrec_nX : Primrec CGame.nX :=
  (Primrec.fst.comp primrec_equivProd).of_eq fun _ => rfl

private theorem primrec_nY : Primrec CGame.nY :=
  (Primrec.fst.comp (Primrec.snd.comp primrec_equivProd)).of_eq fun _ => rfl

private theorem primrec_nA : Primrec CGame.nA :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_equivProd))).of_eq fun _ => rfl

private theorem primrec_nB : Primrec CGame.nB :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    primrec_equivProd)))).of_eq fun _ => rfl

private theorem primrec_weights : Primrec CGame.weights :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_equivProd))))).of_eq fun _ => rfl

/-- One step of the fold computing `inRangeWeight`. -/
private def step (C : CGame) (p : (ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  if p.1.1 < C.nX ∧ p.1.2.1 < C.nY then p.1.2.2 + p.2 else p.2

private theorem primrec_step : Primrec₂ step := by
  have hc : PrimrecPred fun q : CGame × (ℕ × ℕ × ℕ) × ℕ =>
      q.2.1.1 < q.1.nX ∧ q.2.1.2.1 < q.1.nY :=
    PrimrecPred.and
      (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (primrec_nX.comp Primrec.fst))
      (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (primrec_nY.comp Primrec.fst))
  have hs : Primrec fun q : CGame × (ℕ × ℕ × ℕ) × ℕ => q.2.1.2.2 + q.2.2 :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite hc hs (Primrec.snd.comp Primrec.snd)

/-- The in-range weight is primitive recursive. -/
theorem primrec_inRangeWeight : Primrec inRangeWeight :=
  (Primrec.list_foldr primrec_weights (Primrec.const 0) primrec_step).of_eq fun _ => rfl

/-- The validity test is primitive recursive. -/
theorem primrec_validB : Primrec validB := by
  have h : PrimrecPred fun C : CGame => 0 < C.inRangeWeight ∧ 0 < C.nA ∧ 0 < C.nB :=
    PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) primrec_inRangeWeight)
      (PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) primrec_nA)
        (Primrec.nat_lt.comp (Primrec.const 0) primrec_nB))
  refine h.decide.of_eq fun C => ?_
  simp only [validB, C.isValid_iff]

/-- A fixed valid game that is never won: one question pair of weight one, one answer each. -/
def trivialGame : CGame := ⟨1, 1, 1, 1, [(0, 0, 1)], []⟩

theorem trivialGame_isValid : trivialGame.IsValid := by
  rw [isValid_iff]; decide

theorem trivialGame_qValue : trivialGame.qValue = 0 :=
  le_antisymm (Game.qValue_le _ le_rfl fun _ _ _ _ _ _ _ => by
    simp [Game.winProb, toGame, trivialGame]) (Game.qValue_nonneg _)

end CGame

open Nat.Partrec (Code)

/-- The main statement is equivalent to its version with valid games only. -/
theorem haltingReducesToQValueGap_iff_valid :
    HaltingReducesToQValueGap ↔ ∃ f : Nat.Partrec.Code → CGame, Computable f ∧ ∀ c,
      (f c).IsValid ∧ ((c.eval 0).Dom → (f c).qValue = 1) ∧
        (¬(c.eval 0).Dom → (f c).qValue ≤ 1 / 2) := by
  constructor
  · rintro ⟨f, hf, hc⟩
    refine ⟨fun c => bif (f c).validB then f c else CGame.trivialGame,
      Computable.cond (CGame.primrec_validB.to_comp.comp hf) hf (Computable.const _), ?_⟩
    intro c
    by_cases hv : (f c).IsValid
    · have : (f c).validB = true := by simp [CGame.validB, hv]
      simp only [this, cond_true]
      exact ⟨hv, hc c⟩
    · have : (f c).validB = false := by simp [CGame.validB, hv]
      simp only [this, cond_false, CGame.trivialGame_qValue]
      refine ⟨CGame.trivialGame_isValid, fun hd => ?_, fun _ => by norm_num⟩
      have h1 := (hc c).1 hd
      rw [CGame.qValue_eq_zero_of_not_isValid hv] at h1
      norm_num at h1
  · rintro ⟨f, hf, hc⟩
    exact ⟨f, hf, fun c => (hc c).2⟩

/-- A separating game is automatically valid. -/
theorem tsirelsonSeparation_iff_valid :
    TsirelsonSeparation ↔ ∃ C : CGame, C.IsValid ∧ C.qValue < C.coValue := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_, hC⟩
    by_contra hv
    rw [CGame.qValue_eq_zero_of_not_isValid hv, CGame.coValue_eq_zero_of_not_isValid hv] at hC
    exact lt_irrefl _ hC
  · rintro ⟨C, -, hC⟩
    exact ⟨C, hC⟩

end MIPStar
