import Connes.Dinur.BridgePath.Average

/-! The hypotheses used in the two character-square paths. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder

/-- Comparison failures only. An additional rejection may enlarge these events. -/
structure Tests (L A B : Type) where
  c11 : A → B → Bool
  c12 : A → B → Bool
  c13 : A → B → Bool
  c21 : A → B → Bool
  c22 : A → B → Bool
  c23 : A → B → Bool
  c31 : L → A → B → Bool
  c32 : L → A → B → Bool
  c33 : L → A → B → Bool

variable {L R A B ι κ : Type}

def Tests.swap (T : Tests L A B) : Tests L A B :=
  ⟨T.c12, T.c11, T.c13, T.c22, T.c21, T.c23, T.c32, T.c31, T.c33⟩

variable [Fintype L] [Fintype R]

/-- The ordinary caps use all masks. Row 3 uses only the residual masks
at a fixed label, so no hypothesis on the exposed vector is hidden here. -/
structure Caps (ν : Law L R) (M : L × R → Mask A B) (T : Tests L A B) : Prop where
  c11 : SignBound ν.weight (fun z => (M z).a) (fun z => (M z).a') T.c11 (2/3)
  c12 : SignBound ν.weight (fun z => (M z).b) (fun z => (M z).b') T.c12 (2/3)
  c13 : SignBound ν.weight (fun z => (M z).e) (fun z => (M z).e') T.c13 (2/3)
  c21 : SignBound ν.weight (fun z => (M z).c) (fun z => (M z).c') T.c21 (1/2)
  c22 : SignBound ν.weight (fun z => (M z).d) (fun z => (M z).d') T.c22 (1/2)
  c23 : SignBound ν.weight (fun z => (M z).f) (fun z => (M z).f') T.c23 (1/2)
  c31 : ∀ l, SignBound (ν.μ l) (fun r => (M (l,r)).g) (fun r => (M (l,r)).g') (T.c31 l) (2/3)
  c32 : ∀ l, SignBound (ν.μ l) (fun r => (M (l,r)).h) (fun r => (M (l,r)).h') (T.c32 l) (2/3)
  c33 : ∀ l, SignBound (ν.μ l) (fun r => (M (l,r)).i) (fun r => (M (l,r)).i') (T.c33 l) (2/3)

theorem Caps.swap {ν : Law L R} {M : L × R → Mask A B} {T : Tests L A B}
    (h : Caps ν M T) : Caps ν (fun z => (M z).swap) T.swap := by
  refine ⟨h.c12, h.c11, ?_, h.c22, h.c21, ?_, h.c32, h.c31, ?_⟩
  · simp only [Mask.swap_e]
    exact h.c13
  · simp only [Mask.swap_f]
    exact h.c23
  · simp only [Mask.swap_i]
    exact h.c33

theorem Law.inhabited (ν : Law L R) : Nonempty L := by
  by_contra h
  letI : IsEmpty L := not_nonempty_iff.mp h
  have hs := ν.πsum
  simp at hs

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

/-- Norm hypotheses for the extracted strategy. x denotes the common
unnormalised vector and y l the intermediate vector of the label l.
a is the movement budget. e₂,e₃ and m₂,m₃ are the ordinary and row-3
comparison norms, grouped by the two possible column depths. -/
structure Costs (S : Board L A B ι κ) (x : ι × κ → ℂ) (y : L → ι × κ → ℂ)
    (T : Tests L A B) (a e₂ e₃ m₂ m₃ : ℝ) : Prop where
  move : ∀ l, chord x (y l) ≤ a
  c11 : Real.sqrt (event x S.row1 S.col1 T.c11) ≤ e₂
  c12 : Real.sqrt (event x S.row1 S.col2 T.c12) ≤ e₂
  c13 : Real.sqrt (event x S.row1 S.col3 T.c13) ≤ e₃
  c21 : Real.sqrt (event x S.row2 S.col1 T.c21) ≤ e₂
  c22 : Real.sqrt (event x S.row2 S.col2 T.c22) ≤ e₂
  c23 : Real.sqrt (event x S.row2 S.col3 T.c23) ≤ e₃
  c31 : ∀ l, Real.sqrt (event (y l) (S.row3 l) S.col1 (T.c31 l)) ≤ m₂
  c32 : ∀ l, Real.sqrt (event (y l) (S.row3 l) S.col2 (T.c32 l)) ≤ m₂
  c33 : ∀ l, Real.sqrt (event (y l) (S.row3 l) S.col3 (T.c33 l)) ≤ m₃

omit [Fintype L] in
theorem Costs.swap {S : Board L A B ι κ} {x : ι × κ → ℂ} {y : L → ι × κ → ℂ}
    {T : Tests L A B} {a e₂ e₃ m₂ m₃ : ℝ} (h : Costs S x y T a e₂ e₃ m₂ m₃) :
    Costs S.swap x y T.swap a e₂ e₃ m₂ m₃ :=
  ⟨h.move, h.c12, h.c11, h.c13, h.c22, h.c21, h.c23, h.c32, h.c31, h.c33⟩

/-- The price in §6. Input budgets can either include the common scaling
factor or be scaled together after applying this function. -/
def chordPrice (a e₂ e₃ m₂ m₃ : ℝ) : ℝ :=
  2 * ((Real.sqrt (2/3) + 1 / Real.sqrt 2) * (e₂ + e₃)
    + (a + Real.sqrt (2/3) * (2 * m₂ + m₃)))

theorem chordPrice_scale (a e₂ e₃ m₂ m₃ d : ℝ) :
    chordPrice (a*d) (e₂*d) (e₃*d) (m₂*d) (m₃*d) = chordPrice a e₂ e₃ m₂ m₃ * d := by
  unfold chordPrice
  ring

theorem bill_eq_price (a e₂ e₃ m₂ m₃ : ℝ) :
    bill a (2 * Real.sqrt (2/3) * e₂)
      (2 * Real.sqrt (2/3) * m₂) (2 * Real.sqrt (2/3) * m₂)
      (2 * Real.sqrt (2/3) * m₃) (2 * Real.sqrt (2/3) * e₃)
      (2 * Real.sqrt (1/2) * e₃) (2 * Real.sqrt (1/2) * e₂) =
    chordPrice a e₂ e₃ m₂ m₃ := by
  unfold bill chordPrice
  rw [Real.sqrt_div (show (0 : ℝ) ≤ 1 by norm_num), Real.sqrt_one]
  ring

end MIPStar.Connes.Dinur.BridgePath
