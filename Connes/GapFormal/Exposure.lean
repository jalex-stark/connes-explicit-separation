import Connes.GapFormal.ProjectedPair

/-! Dinur/paper/costexpose.tex, lem:exposed. Both local refinements give
a single vector realization retaining their two complementary image cuts. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 1600000

variable {X Y A B ι κ J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]

/-- One fresh question pair. The vector norms use the original conditional laws. Measurements and
image projections are functions of local prompts (lem:exposed). -/
structure Exposure (G : Game X Y A B) (price : J → Penalty) (U V : Type)
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] where
  P : X → Lens A U
  Q : Y → Lens B V
  z : X → Y → U × V → ℂ
  u : X → U × V → ℂ
  v : Y → U × V → ℂ
  D : X → Y → ℝ
  fix_z : ∀ x y, ((P x).cut ⊗ₖ (Q y).cut) *ᵥ z x y = z x y
  fix_u : ∀ x, ((P x).cut ⊗ₖ (1 : Op V)) *ᵥ u x = u x
  fix_v : ∀ y, ((1 : Op U) ⊗ₖ (Q y).cut) *ᵥ v y = v y
  norm_u : ∀ x, BridgeJoin.sq (u x) = ∑ y, rightLaw G x y * BridgeJoin.sq (z x y)
  norm_v : ∀ y, BridgeJoin.sq (v y) = ∑ x, leftLaw G y x * BridgeJoin.sq (z x y)
  cost : ∀ x y, Cost price
    (BridgeJoin.sq (z x y - u x) + BridgeJoin.sq (z x y - v y))
    (BridgeJoin.sq (((P x).cut ⊗ₖ (Q y).cut) *ᵥ (z x y - u x)) +
      BridgeJoin.sq (((P x).cut ⊗ₖ (Q y).cut) *ᵥ (z x y - v y))) (D x y)

variable {G : Game X Y A B} {price : J → Penalty}
  {M : X → Op ι} {N : Y → Op κ} {e : X → A → Op ι} {f : Y → B → Op κ}
  (L : Refinement M e (leftLaw G) price) (R : Refinement N f (rightLaw G) price)
  (ψ : ι × κ → ℂ)

/-- Tensor the factors. The conditional means use the same isometries (lem:exposed). -/
def expose : Exposure G price (Fin L.n) (Fin R.n) where
  P := L.P
  Q := R.P
  z x y := (L.V x ⊗ₖ R.V y) *ᵥ ψ
  u x := (L.V x ⊗ₖ R.W x) *ᵥ ψ
  v y := (L.W y ⊗ₖ R.V y) *ᵥ ψ
  D x y := pair ψ (M x) (R.D y x) + pair ψ (L.D x y) (N y)
  fix_z x y := by rw [mulVec_mulVec,← mul_kronecker_mul,L.fixed,R.fixed]
  fix_u x := by rw [mulVec_mulVec,← mul_kronecker_mul,L.fixed,Matrix.one_mul]
  fix_v y := by rw [mulVec_mulVec,← mul_kronecker_mul,R.fixed,Matrix.one_mul]
  norm_u x := by simp only [sq_factor,L.exact_gram,R.exact_gram,R.cond_gram,pair_mix_r]
  norm_v y := by simp only [sq_factor,L.exact_gram,R.exact_gram,L.cond_gram,pair_mix_l]
  cost x y := by
    have hm : 0 ≤ M x := (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq
      (L.exact_gram x)
    have hn : 0 ≤ N y := (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq
      (R.exact_gram y)
    simp only [← Matrix.sub_mulVec,← tensor_sub_l,← tensor_sub_r,
      mulVec_mulVec,← mul_kronecker_mul,L.fixed,R.fixed,sq_factor,L.exact_gram,R.exact_gram]
    exact (R.right ψ x y hm).add (L.left ψ x y hn)

/-- Recover every actual joint mass, including events finer than the verifier (lem:exposed). -/
theorem expose_law (x : X) (y : Y) (a : A) (b : B) :
    pair ((expose L R ψ).z x y) ((L.P x).E a) ((R.P y).E b) = pair ψ (e x a) (f y b) := by
  change pair ((L.V x ⊗ₖ R.V y) *ᵥ ψ) _ _ = _
  rw [pair_factor,L.refine,R.refine]

/-- The realized vector charge averages to the sum of the two entropy costs (lem:exposed). -/
theorem expose_cost : avg G (expose L R ψ).D = leftCost G ψ M N + rightCost G ψ M N := by
  change avg G (fun x y => pair ψ (M x) (R.D y x) + pair ψ (L.D x y) (N y)) = _
  rw [avg_add,right_mean ψ G R,left_mean ψ G L,add_comm]

#print axioms expose
#print axioms expose_law
#print axioms expose_cost
end MIPStar.GapFormal.Image
