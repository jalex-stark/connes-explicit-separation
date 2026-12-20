import Connes.Dinur.BridgeWalsh.Tangent
import Mathlib.Data.Matrix.Block

/-! Off-diagonal self-adjoint dilation of one contraction and direct sum over paths. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v : ℝ}

lemma ip_elim (x x' : ι → ℂ) (y y' : κ → ℂ) :
    ip (Sum.elim x y) (Sum.elim x' y') = ip x x' + ip y y' := by
  simp only [ip, dotProduct, Fintype.sum_sum_type, Pi.star_apply,
    Sum.elim_inl, Sum.elim_inr, Complex.add_re]

lemma sq_elim (x : ι → ℂ) (y : κ → ℂ) :
    BridgeJoin.sq (Sum.elim x y) = BridgeJoin.sq x + BridgeJoin.sq y :=
  ip_elim x x y y

lemma sq_parts (x : ι ⊕ κ → ℂ) :
    BridgeJoin.sq x = BridgeJoin.sq (x ∘ Sum.inl) + BridgeJoin.sq (x ∘ Sum.inr) := by
  simp only [BridgeJoin.sq, dotProduct, Fintype.sum_sum_type, Pi.star_apply,
    Function.comp_apply, Complex.add_re]

lemma diagonal_small {A : Op ι} {D : Op κ} (ha : Small A v) (hd : Small D v) :
    Small (fromBlocks A 0 0 D) v := by
  intro x
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, add_zero, sq_elim,
    sq_parts x, mul_add]
  exact add_le_add (ha _) (hd _)

lemma off_small {B C : Op ι} (hb : Small B v) (hc : Small C v) :
    Small (fromBlocks 0 B C 0) v := by
  intro x
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, add_zero, sq_elim,
    sq_parts x, add_comm (BridgeJoin.sq (x ∘ Sum.inl)), mul_add]
  exact add_le_add (hb _) (hc _)

/-- An instance of the self-adjoint inequality. -/
structure Trial (ι : Type) [Fintype ι] (v : ℝ) where
  B : Op ι
  J : Op ι
  sym : Bᴴ = B
  small : Small B 1
  star : Jᴴ = J
  proj : J * J = J
  restricted : Small (B * J) v

namespace Trial
variable (P : Trial ι v) (Q : Trial κ v)

def accepted (x : ι → ℂ) : ℝ := BridgeJoin.sq (P.J *ᵥ x)
def deficit (x : ι → ℂ) : ℝ := BridgeJoin.sq x - ip x (P.B *ᵥ x)

def join : Trial (ι ⊕ κ) v where
  B := fromBlocks P.B 0 0 Q.B
  J := fromBlocks P.J 0 0 Q.J
  sym := by simp only [fromBlocks_conjTranspose, P.sym, Q.sym, conjTranspose_zero]
  small := diagonal_small P.small Q.small
  star := by simp only [fromBlocks_conjTranspose, P.star, Q.star, conjTranspose_zero]
  proj := by simp [fromBlocks_multiply, P.proj, Q.proj]
  restricted := by
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    exact diagonal_small P.restricted Q.restricted

lemma accepted_join (x : ι → ℂ) (y : κ → ℂ) :
    (P.join Q).accepted (Sum.elim x y) = P.accepted x + Q.accepted y := by
  simp only [accepted, join, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero, sq_elim]
  rfl

lemma deficit_join (x : ι → ℂ) (y : κ → ℂ) :
    (P.join Q).deficit (Sum.elim x y) = P.deficit x + Q.deficit y := by
  simp only [deficit, join, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero, sq_elim,
    ip_elim, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  ring

variable [DecidableEq ι] [DecidableEq κ]

/-- Two paths with equal weights on the four data cells. -/
theorem two (hv : 0 ≤ v) (hv1 : v < 1) (x : ι → ℂ) (y : κ → ℂ) :
    Real.sqrt ((P.accepted x + Q.accepted y) / 4) ≤
    Real.sqrt v * Real.sqrt ((BridgeJoin.sq x + BridgeJoin.sq y) / 4) +
    Real.sqrt (1-v) * Real.sqrt ((P.deficit x + Q.deficit y) / 4) := by
  let E := P.join Q
  have h := projection_bound E.sym E.small E.star E.proj hv hv1 E.restricted (Sum.elim x y)
  change Real.sqrt ((P.join Q).accepted (Sum.elim x y)) ≤ _ +
    _ * Real.sqrt ((P.join Q).deficit (Sum.elim x y)) at h
  rw [accepted_join, deficit_join, sq_elim] at h
  simp only [Real.sqrt_div' _ (show (0 : ℝ) ≤ 4 by norm_num), ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

end Trial

/-- B has off-diagonal entries C and C*, while J selects the winning outcomes
at each end. C maps the second endpoint toward the first. -/
def crossed (C L M : Op ι) (hc : Small C 1) (hl : Lᴴ = L) (hl2 : L * L = L)
    (hm : Mᴴ = M) (hm2 : M * M = M) (hp : Small (Cᴴ * L) v) (hr : Small (C * M) v) :
    Trial (ι ⊕ ι) v where
  B := fromBlocks 0 C Cᴴ 0
  J := fromBlocks L 0 0 M
  sym := by simp [fromBlocks_conjTranspose]
  small := off_small hc (hc.adjoint zero_le_one)
  star := by simp [fromBlocks_conjTranspose, hl, hm]
  proj := by simp [fromBlocks_multiply, hl2, hm2]
  restricted := by
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    exact off_small hr hp

#print axioms Trial.two
#print axioms crossed
end MIPStar.Connes.Dinur.BridgeWalsh
