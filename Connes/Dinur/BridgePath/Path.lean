import Connes.Dinur.BridgePath.Interface

/-! The sampled chord estimate of §6 for both orders of the first two columns. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 1000000

variable {L R A B ι κ : Type} [Fintype L] [Fintype R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

def Board.sampled (S : Board L A B ι κ) (ν : Law L R) (M : L × R → Mask A B)
    (x : ι × κ → ℂ) : ℝ := rms ν.weight (fun z => S.endpoint x (M z))

variable {S : Board L A B ι κ} {ν : Law L R} {M : L × R → Mask A B} {T : Tests L A B}
  {x : ι × κ → ℂ} {y : L → ι × κ → ℂ} {a e₂ e₃ m₂ m₃ : ℝ}

/-- One sampled path. The hypothesis on each bottom row uses the common
vector y of the chosen label, even though three different columns are tested. -/
theorem sampled_path (hc : Caps ν M T) (h : Costs S x y T a e₂ e₃ m₂ m₃) :
    S.sampled ν M x ≤ chordPrice a e₂ e₃ m₂ m₃ := by
  obtain ⟨l⟩ := ν.inhabited
  have am : 0 ≤ a := (chord_nn _ _).trans (h.move l)
  have m2 : 0 ≤ m₂ := (Real.sqrt_nonneg _).trans (h.c32 l)
  have m3 : 0 ≤ m₃ := (Real.sqrt_nonneg _).trans (h.c33 l)
  have move : rms ν.weight (fun z => chord x (y z.1)) ≤ a :=
    (rms_mono ν.nn (fun _ => chord_nn _ _) (fun z => h.move z.1)).trans_eq
      (rms_const ν.total a am)
  have k1 : (0 : ℝ) ≤ 2/3 := by norm_num
  have k2 : (0 : ℝ) ≤ 1/2 := by norm_num
  have b := average_step x S.row1 S.col2
    (fun z => (M z).b) (fun z => (M z).b') hc.c12 k1 h.c12
  have q := conditional_step ν y S.row3 S.col2
    (fun z => (M z).h) (fun z => (M z).h') hc.c32 k1 m2 h.c32
  have g := conditional_step ν y S.row3 S.col1
    (fun z => (M z).g) (fun z => (M z).g') hc.c31 k1 m2 h.c31
  have i := conditional_step ν y S.row3 S.col3
    (fun z => (M z).i) (fun z => (M z).i') hc.c33 k1 m3 h.c33
  have e := average_step x S.row1 S.col3
    (fun z => (M z).e) (fun z => (M z).e') hc.c13 k1 h.c13
  have f := average_step x S.row2 S.col3
    (fun z => (M z).f) (fun z => (M z).f') hc.c23 k2 h.c23
  have c := average_step x S.row2 S.col1
    (fun z => (M z).c) (fun z => (M z).c') hc.c21 k2 h.c21
  have point := fun z : L × R => S.path z.1 (M z) x (y z.1)
  have first := rms_mono ν.nn (fun z => chord_nn _ _) point
  refine first.trans ?_
  refine (rms_bill ν.nn _ _ _ _ _ _ _ _).trans ?_
  exact (bill_mono move b q g i e f c).trans_eq (bill_eq_price ..)

/-- Both sampled endpoint chords, with exactly the constants of §6. For the
first path the endpoints are aD, χdA. For the second they are bC, χcB. -/
theorem both_paths (hc : Caps ν M T) (h : Costs S x y T a e₂ e₃ m₂ m₃) :
    S.sampled ν M x ≤ chordPrice a e₂ e₃ m₂ m₃ ∧
    S.swap.sampled ν (fun z => (M z).swap) x ≤ chordPrice a e₂ e₃ m₂ m₃ :=
  ⟨sampled_path hc h, sampled_path hc.swap h.swap⟩

/-- The common factor in the shift lemma is sqrt(1-P). Substitute
a = A_r, e₂ = E_(t,2), e₃ = E_(t,ℓ), m₂ = D_(r,2)+B₂, m₃ = D_(r,ℓ)+B_ℓ. -/
theorem segment {P : ℝ} (hc : Caps ν M T)
    (h : Costs S x y T (a * Real.sqrt (1-P))
      (e₂ * Real.sqrt (1-P)) (e₃ * Real.sqrt (1-P))
      (m₂ * Real.sqrt (1-P)) (m₃ * Real.sqrt (1-P))) :
    S.sampled ν M x ≤ chordPrice a e₂ e₃ m₂ m₃ * Real.sqrt (1-P) ∧
    S.swap.sampled ν (fun z => (M z).swap) x ≤ chordPrice a e₂ e₃ m₂ m₃ * Real.sqrt (1-P) := by
  rw [← chordPrice_scale]
  exact both_paths hc h

#print axioms sampled_path
#print axioms both_paths
#print axioms segment
end MIPStar.Connes.Dinur.BridgePath
