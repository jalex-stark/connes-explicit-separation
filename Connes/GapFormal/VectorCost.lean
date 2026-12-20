import Connes.GapFormal.Exterior
import Connes.GapFormal.LocalCost

/-! Dinur/paper/costexpose.tex, lem:exposed. The remaining analytic
claim concerns local projective measurements and vector-valued functions. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Connes.Dinur.Transfer
open Image Finset Matrix
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 1200000

variable {X Y A B J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B} {price : J → Penalty}
  {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Loss on the question-dependent vector at the actual verifier (lem:exposed). -/
def loss (S : Exposure G price U V) (x : X) (y : Y) :=
  event (S.z x y) (S.P x).toProjectors (S.Q y).toProjectors (reject G x y)

/-- Prefix transfer in costtranscript.tex uses the two parts of D separately. The changes to U
and V are charged using the same finite quadrature (lem:exposed). -/
def Separate (S : Exposure G price U V) : Prop :=
  ∀ x y, ∃ a b, S.D x y = a+b ∧
    Cost price (BridgeJoin.sq (S.z x y-S.u x))
      (BridgeJoin.sq (S.both x y *ᵥ (S.z x y-S.u x))) a ∧
    Cost price (BridgeJoin.sq (S.z x y-S.v y))
      (BridgeJoin.sq (S.both x y *ᵥ (S.z x y-S.v y))) b

/-- The two realized refinements satisfy the separate vector cost bounds (lem:exposed). -/
theorem separate {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : X → Op ι} {N : Y → Op κ} {e : X → A → Op ι} {f : Y → B → Op κ}
    (L : Refinement M e (leftLaw G) price) (R : Refinement N f (rightLaw G) price)
    (ψ : ι × κ → ℂ) : Separate (expose L R ψ) := by
  intro x y
  have hm : 0 ≤ M x := (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq
    (L.exact_gram x)
  have hn : 0 ≤ N y := (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq
    (R.exact_gram y)
  refine ⟨pair ψ (M x) (R.D y x),pair ψ (L.D x y) (N y),rfl,?_⟩
  simp only [Exposure.both,expose,← Matrix.sub_mulVec,← tensor_sub_l,← tensor_sub_r,
    mulVec_mulVec,← mul_kronecker_mul,L.fixed,R.fixed,sq_factor,L.exact_gram,R.exact_gram]
  exact ⟨R.right ψ x y hm,L.left ψ x y hn⟩

/-- One-trial task after simultaneous dilation and projection accounting (lem:exposed). -/
def VectorCost (G : Game X Y A B) (price : J → Penalty)
    (r : Rates) (a : Price) (w : X → Y → ℝ) : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (S : Exposure G price U V), Separate S → Dues r a (avg G (loss S)) (avg G S.D)
      (avg G (fun x y => w x y * BridgeJoin.sq (S.z x y)))

/-- The reduction uses one PVM per local prompt and only finitely many prices. Sums over all
flags are handled separately by the homogeneous branch lemma (lem:exposed). -/
theorem VectorCost.localCost [Nonempty A] [Nonempty B] [Fintype J] {r : Rates} {a : Price}
    {w : X → Y → ℝ} (h : VectorCost G price r a w) : LocalCost G r a w := by
  intro ι κ _ _ _ _ ψ M N e f he hf hM hN
  obtain ⟨L⟩ := refinement price M e (leftLaw G) (left_nn G)
    (fun _ => posterior_total _) he hM
  obtain ⟨R⟩ := refinement price N f (rightLaw G) (right_nn G)
    (fun _ => posterior_total _) hf hN
  let S := expose L R ψ
  have hL : avg G (loss S) = fresh G ψ e f := by
    have inv (b : Bool) (r : ℝ) : (if !b then r else 0) = (if b then 0 else r) := by
      cases b <;> rfl
    change avg G (fun x y => event ((expose L R ψ).z x y)
      (L.P x).toProjectors (R.P y).toProjectors (reject G x y)) = _
    simp only [fresh,event,reject,expose_law,inv]
  have hz (x y) : BridgeJoin.sq (S.z x y) = pair ψ (M x) (N y) := by
    change BridgeJoin.sq ((L.V x ⊗ₖ R.V y) *ᵥ ψ) = _
    rw [sq_factor,L.exact_gram,R.exact_gram]
  have hD : avg G S.D = leftCost G ψ M N + rightCost G ψ M N := expose_cost L R ψ
  simpa only [hz,hD,hL] using h _ _ S (separate L R ψ)

#print axioms separate
#print axioms VectorCost.localCost
end MIPStar.GapFormal.Signal
