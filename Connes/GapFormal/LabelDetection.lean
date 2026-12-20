import Connes.GapFormal.LabelFailure

/-! Dinur/paper/costpacked.tex and costreuse.tex. At a common vector
apply the list discrepancy bound to each losing recovered pair. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Decoder
variable {F A B X Y ι κ Z : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (P : Projectors A ι) (Q : Projectors B κ)
  (s : A → Bool) (t : B → Bool) (u : ι × κ → ℂ)

variable [Fintype Z] [DecidableEq F] (p : Draw Z)
  (f : Z → A → F) (g : Z → B → F)

/-- Lower bound on detecting unequal records by the short list (sec:packed). -/
def separation : ℝ := 1-2/262144

/-- Factor the common-event coefficient into detection and address loss (sec:packed). -/
lemma coefficient : W.γ = separation*(975/1000) := by norm_num [W.γ,separation]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Use the two-root collision bound or charge a failed local condition (sec:packed). -/
private lemma single {x : ℝ} (hx : 0 ≤ x) (i j k : Bool) (v w : Z → F)
    (h : i → j → k → p.E (fun z => if v z = w z then 1 else 0) ≤ 2/262144) :
    separation*(if i then x else 0) ≤
      (if !j then x else 0)+(if !k then x else 0)+
      p.E (fun z => if j && k && decide (v z ≠ w z) then x else 0) := by
  by_cases hj : j
  · by_cases hk : k
    · simp only [hj,hk,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,
        zero_add,decide_eq_true_eq]
      by_cases hi : i
      · have e := mul_le_mul_of_nonneg_right (h hi hj hk) hx
        have h' : p.E (fun z => if v z ≠ w z then x else 0) =
            x-p.E (fun z => if v z = w z then 1 else 0)*x := by
          rw [← p.scale']
          conv_rhs => lhs; rw [← p.const x]
          rw [← p.sub]
          refine p.cong fun z => ?_
          by_cases hv : v z = w z <;> simp [hv]
        rw [if_pos hi,h',separation]
        linarith only [e]
      · rw [if_neg hi,mul_zero]
        exact p.nn fun z => by split <;> first | exact hx | exact le_rfl
    · cases i <;> simp [hj,hk,p.const,separation] <;> linarith only [hx]
  · cases i <;> cases k <;> simp [hj,p.const,separation] <;> linarith only [hx]

variable [Fintype F]

/-- Detection after averaging the fresh 86-bit index. Both decoder measurements and the common
vector are fixed before the index (sec:packed). -/
theorem at_pair (b : A → B → Bool)
    (h : ∀ i j, b i j → s i → t j →
      p.E (fun z => if f z i = g z j then 1 else 0) ≤ 2/262144) :
    separation*event u P Q b ≤ N₂ (failL P s *ᵥ u)+N₂ (failR Q t *ᵥ u)+
      p.E (fun z => N₂ (Stack.mismatch P Q s t (f z) (g z) *ᵥ u)) := by
  rw [left_event P Q,right_event P Q]
  simp only [Stack.mismatch_event,event,p.sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => single p
    (pair_nn u (P.pos _) (Q.pos _)) _ _ _ (fun z => f z i) (fun z => g z j) (h i j)

end Decoder
#print axioms Decoder.coefficient
#print axioms Decoder.at_pair
end MIPStar.GapFormal.ScalePrice
