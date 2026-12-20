import Connes.GapFormal.RollBound
import Connes.GapFormal.TwoSuccess

/-! costtranscript.tex eq:ends. Three comparisons on the original vector. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Wire Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable [Fintype A] [Fintype B] [Fintype G] [Fintype L] [Fintype T] [DecidableEq T]
  (u : ι × κ → ℂ) (P : Projectors G ι) (Q : Projectors L κ)
  (M : Projectors A ι) (N : Projectors B κ)
  (s : G → Bool) (t : L → Bool) (f : G → T) (g : L → T) (a : A → T) (b : B → T)

/-- Error probability of a comparison restricted to successful outcomes (eq:ends). -/
def err := event u P Q (Stack.disagree s t f g)

omit [Fintype T] in
/-- Restricted comparison error is nonnegative (eq:ends). -/
lemma err_nn : 0 ≤ err u P Q s t f g := event_nn ..

omit [Fintype T] in
/-- Reversing the players preserves the restricted comparison error (eq:ends). -/
lemma rev :
    err (reverse u) Q P t s g f = err u P Q s t f g := by
  rw [err,err,← reversed_event P Q u]
  congr 1
  funext i j
  simp only [Stack.disagree,show g i ≠ f j ↔ f j ≠ g i from ne_comm,Bool.and_comm (t i)]

open Stack
local notation "allOk" => (fun _ => true)

/-- Bound the root endpoint error by the costs of three intermediate comparisons (eq:ends). -/
theorem three :
    √(err u P Q s t f g) ≤ √(err u P N s allOk f b)+
      √(err u M N allOk allOk a b)+√(err u M Q allOk t a g) := by
  have h := two_success (predict P s f).onLeft (predict Q t g).onRight u u
    (predict N allOk b).onRight (predict M allOk a).onLeft (tensor_across _ _)
    (by rw [right_S,predict_true,one_kronecker_one])
    (by rw [left_S,predict_true,one_kronecker_one])
    (tensor_across _ _) (tensor_across _ _)
  have v : (1/2:ℝ) • (u+u) = u := by module
  rw [v,dist_symm _ _ u u (tensor_across _ _).symm,(tensor_across _ _).same,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  simp only [err,← mismatch_event,mismatch]
  exact h

#print axioms three
end MIPStar.GapFormal.ScalePrice.First.Arc
