import Connes.Dinur.BridgeHybrid.Group

/-!
Single-side arrays and extension to the joint outcome array. Appending a
measurement is an isometry on *every* input array, including the intermediate
opposite copy used as a comparison witness.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B D ι κ : Type} [Fintype A] [Fintype B] [Fintype D]

def stack (v : A → D → ℂ) (p : A × D) : ℂ := v p.1 p.2

theorem sq_stack (v : A → D → ℂ) :
    BridgeJoin.sq (stack v) = ∑ a, BridgeJoin.sq (v a) := by
  simp [BridgeJoin.sq, dotProduct, stack, Fintype.sum_prod_type]

theorem sq_slice (v : A × D → ℂ) :
    BridgeJoin.sq v = ∑ a, BridgeJoin.sq (fun d => v (a,d)) :=
  sq_stack (fun a d => v (a,d))

omit [Fintype A] [Fintype D] in
theorem stack_sub (v w : A → D → ℂ) :
    stack v - stack w = stack (fun a => v a - w a) := rfl

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def leftArray (v : ι × κ → ℂ) (P : Projectors A ι) : A × ι × κ → ℂ :=
  stack fun a => (P.E a ⊗ₖ (1 : Op κ)) *ᵥ v

def rightArray (v : ι × κ → ℂ) (Q : Projectors B κ) : B × ι × κ → ℂ :=
  stack fun b => ((1 : Op ι) ⊗ₖ Q.E b) *ᵥ v

def bothArray (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ) :
    A × B × ι × κ → ℂ :=
  stack fun a => stack fun b => (P.E a ⊗ₖ Q.E b) *ᵥ v

def appendL (P : Projectors A ι) (w : B × ι × κ → ℂ) : A × B × ι × κ → ℂ :=
  stack fun a => stack fun b => (P.E a ⊗ₖ (1 : Op κ)) *ᵥ (fun d => w (b,d))

def appendR (Q : Projectors B κ) (w : A × ι × κ → ℂ) : A × B × ι × κ → ℂ :=
  stack fun a => stack fun b => ((1 : Op ι) ⊗ₖ Q.E b) *ᵥ (fun d => w (a,d))

theorem sq_left (v : ι × κ → ℂ) (P : Projectors A ι) :
    BridgeJoin.sq (leftArray v P) = BridgeJoin.sq v := by
  simp only [leftArray, sq_stack, sq_factor, gram, proj_star, P.proj, conjTranspose_one,
    Matrix.one_mul, ← pair_sum_l, P.sum, pair_one]

theorem sq_right (v : ι × κ → ℂ) (Q : Projectors B κ) :
    BridgeJoin.sq (rightArray v Q) = BridgeJoin.sq v := by
  simp only [rightArray, sq_stack, sq_factor, gram, proj_star, Q.proj, conjTranspose_one,
    Matrix.one_mul, ← pair_sum_r, Q.sum, pair_one]

theorem sq_appendL (P : Projectors A ι) (w : B × ι × κ → ℂ) :
    BridgeJoin.sq (appendL P w) = BridgeJoin.sq w := by
  simp only [appendL, sq_stack]
  rw [sum_comm, sq_slice w]
  refine sum_congr rfl fun b _ => ?_
  simpa only [leftArray, sq_stack] using sq_left (fun d => w (b,d)) P

theorem sq_appendR (Q : Projectors B κ) (w : A × ι × κ → ℂ) :
    BridgeJoin.sq (appendR Q w) = BridgeJoin.sq w := by
  simp only [appendR, sq_stack]
  rw [sq_slice w]
  refine sum_congr rfl fun a _ => ?_
  simpa only [rightArray, sq_stack] using sq_right (fun d => w (a,d)) Q

theorem chord_appendL (P : Projectors A ι) (w z : B × ι × κ → ℂ) :
    chord (appendL P w) (appendL P z) = chord w z := by
  have sub : appendL P w - appendL P z = appendL P (w-z) := by
    funext p
    obtain ⟨a,b,d⟩ := p
    exact congrFun (Matrix.mulVec_sub (P.E a ⊗ₖ (1 : Op κ))
      (fun x => w (b,x)) (fun x => z (b,x))).symm d
  rw [chord, sub, sq_appendL, chord]

theorem chord_appendR (Q : Projectors B κ) (w z : A × ι × κ → ℂ) :
    chord (appendR Q w) (appendR Q z) = chord w z := by
  have sub : appendR Q w - appendR Q z = appendR Q (w-z) := by
    funext p
    obtain ⟨a,b,d⟩ := p
    exact congrFun (Matrix.mulVec_sub ((1 : Op ι) ⊗ₖ Q.E b)
      (fun x => w (a,x)) (fun x => z (a,x))).symm d
  rw [chord, sub, sq_appendR, chord]

theorem appendL_right (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ) :
    appendL P (rightArray v Q) = bothArray v P Q := by
  funext p
  obtain ⟨a,b,d⟩ := p
  change ((P.E a ⊗ₖ (1 : Op κ)) *ᵥ (((1 : Op ι) ⊗ₖ Q.E b) *ᵥ v)) d =
    ((P.E a ⊗ₖ Q.E b) *ᵥ v) d
  rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem appendR_left (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ) :
    appendR Q (leftArray v P) = bothArray v P Q := by
  funext p
  obtain ⟨a,b,d⟩ := p
  change (((1 : Op ι) ⊗ₖ Q.E b) *ᵥ ((P.E a ⊗ₖ (1 : Op κ)) *ᵥ v)) d =
    ((P.E a ⊗ₖ Q.E b) *ᵥ v) d
  rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

#print axioms chord_appendL
#print axioms chord_appendR
#print axioms appendL_right
#print axioms appendR_left

end MIPStar.Connes.Dinur.BridgeHybrid
