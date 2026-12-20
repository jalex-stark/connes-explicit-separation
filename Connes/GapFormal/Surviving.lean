import Connes.GapFormal.CollisionBounds

/-! Dinur/paper/costpacked.tex, sec:packed. Use both collision conditions from costcoherent.tex,
eq:coherent. The second factor permits a challenge-dependent projection. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)

/-- Off-diagonal pairs surviving the visible grouping (eq:coherent). -/
theorem Collision.omitted (e : Collision μ f δ) (hd : 0 ≤ δ) :
    μ.E (fun z => ∑ a, sqF (tile C (f z) (off C X) a)) ≤ δ*sqF X := by
  simp only [off_ordered,μ.sum]
  calc
    _ ≤ ∑ p, ∑ q, δ*sqF (C.E q*(X*C.E p)) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => e.pay hd q p (sqF_nn _)
    _ = _ := by simp only [← Finset.mul_sum,resolve_l,resolve_r]

omit [Fintype Z] in
/-- Challenge-conditional second charge. The projection ignores the hash (eq:coherent). -/
lemma Collision.diagonal_fixed (h : Collision ν g χ) (hc : 0 ≤ χ)
    (f : Z → P → A) (z : Z) (R : A → Op ι) :
    ν.E (fun w => ∑ a : A × B, sqF (tile C (jointLabel f g (z,w))
      (off C (R a.1)*pinch C X) a)) ≤ χ*∑ p, sqF (R (f z p)*(C.E p*X*C.E p)) := by
  simp only [off_right_ordered C _ X (fun a : A × B => R a.1),ν.sum]
  calc
    _ ≤ ∑ p, ∑ q, χ*sqF (C.E q*(R (f z p)*(C.E p*X*C.E p))) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => h.fixed hc f z q p (sqF_nn _)
    _ = _ := by simp only [← Finset.mul_sum,resolve_l]

/-- Apply after fixing the address, seed and previous challenges (eq:coherent). -/
def Rare (μ : Draw Z) (f : Z → P → A) (R : Z → A → Op ι) (δ : ℝ) : Prop :=
  ∀ p (Y : Op ι), μ.E (fun z => sqF (R z (f z p)*Y)) ≤ δ*sqF Y

/-- Use the hash collision and the rare challenge projection on the pinched term (eq:coherent). -/
theorem Collision.diagonal (h : Collision ν g χ) (hc : 0 ≤ χ) (hd : 0 ≤ δ)
    {R : Z → A → Op ι} (e : Rare μ f R δ) :
    (μ.product ν).E (fun z => ∑ a : A × B, sqF (tile C (jointLabel f g z)
      (off C (R z.1 a.1)*pinch C X) a)) ≤ χ*δ*sqF X := by
  rw [Draw.product_E]
  refine (μ.mono fun z => h.diagonal_fixed C X hc f z (R z)).trans ?_
  rw [μ.scale,μ.sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have ht := mul_le_mul_of_nonneg_left (pinch_sq C X) hd
  rw [← resolve_r C (pinch C X),Finset.mul_sum] at ht
  refine le_trans ?_ ht
  apply sum_le_sum
  intro p _
  rw [pinch_right]
  exact e p _

#print axioms Collision.omitted
#print axioms Collision.diagonal
end MIPStar.GapFormal.HS
