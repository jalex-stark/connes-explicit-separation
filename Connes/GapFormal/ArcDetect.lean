import Connes.GapFormal.ArcCross

/-! costtranscript.tex eq:ends. Separate failure from detection on two successes. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Minimum detection probability used for two successful labels (eq:ends). -/
def fraction : ℝ := 99/100

variable {Z : Type} [Fintype A] [Fintype B] (P : Projectors A ι) (Q : Projectors B κ)
  (s : A → Bool) (t : B → Bool) (u : ι × κ → ℂ)

variable [Fintype Z] [DecidableEq F] (p : Draw Z)
  (f : Z → A → F) (g : Z → B → F)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Use the raw collision bound or charge one of the two failed local conditions (eq:ends). -/
private lemma unitDetect {x : ℝ} (hx : 0 ≤ x) (i j k : Bool) (v w : Z → F)
    (h : i → j → k → p.E (fun z => if v z = w z then 1 else 0) ≤ 460/262144) :
    fraction*(if i then x else 0) ≤
      fraction*(if !j then x else 0)+fraction*(if !k then x else 0)+
      p.E (fun z => if j && k && decide (v z ≠ w z) then x else 0) := by
  by_cases hj : j
  · by_cases hk : k
    · simp only [hj,hk,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,
        mul_zero,zero_add,decide_eq_true_eq]
      by_cases hi : i
      · have e := mul_le_mul_of_nonneg_right (h hi hj hk) hx
        have h' : p.E (fun z => if v z ≠ w z then x else 0) =
            x-p.E (fun z => if v z = w z then 1 else 0)*x := by
          rw [← p.scale']
          conv_rhs => lhs; rw [← p.const x]
          rw [← p.sub]
          refine p.cong fun z => ?_
          by_cases hv : v z = w z <;> simp [hv]
        rw [if_pos hi,h',fraction]
        linarith only [e,hx]
      · rw [if_neg hi,mul_zero]
        exact p.nn fun z => by split <;> first | exact hx | exact le_rfl
    · cases i <;> simp [hj,hk,p.const,fraction]
      linarith only [hx]
  · cases i <;> cases k <;> simp [hj,p.const,fraction] <;> linarith only [hx]

variable [Fintype F]

/-- Detection after averaging the fresh weight. Both decoder measurements and the common vector
are fixed before the index (eq:ends). -/
theorem detect (b : A → B → Bool)
    (h : ∀ i j, b i j → s i → t j →
      p.E (fun z => if f z i = g z j then 1 else 0) ≤ 460/262144) :
    fraction*event u P Q b ≤ fraction*N₂ (failL P s *ᵥ u)+
      fraction*N₂ (failR Q t *ᵥ u)+
      p.E (fun z => N₂ (Stack.mismatch P Q s t (f z) (g z) *ᵥ u)) := by
  rw [left_event P Q,right_event P Q]
  simp only [Stack.mismatch_event,event,p.sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => unitDetect p
    (pair_nn u (P.pos _) (Q.pos _)) _ _ _ (fun z => f z i) (fun z => g z j) (h i j)

#print axioms detect
end MIPStar.GapFormal.ScalePrice.First.Arc
