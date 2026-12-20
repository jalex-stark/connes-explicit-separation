import Connes.GapFormal.DiagonalPart

/-! Dinur/paper/costcoherent.tex eq:coherent. The two sandwiched
factors. The first factor is summed using the actual full PVM. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable [DecidableEq ι] [DecidableEq κ] {A P : Type} [Fintype A] [Fintype P]
  {Y : Matrix κ ι ℂ}

namespace Polar
variable (p : Polar Y)

/-- Compress an opposite effect by the contractive polar factor (eq:coherent). -/
def compress (B : Op κ) := p.Vᴴ*B*p.V

omit [DecidableEq κ] in
/-- Polar compression preserves positivity (eq:coherent). -/
lemma compress_nn {B : Op κ} (hb : 0 ≤ B) : 0 ≤ p.compress B :=
  (hb.posSemidef.conjTranspose_mul_mul_same _).nonneg

/-- Compression of an effect stays below the identity (eq:coherent). -/
lemma compress_le {B : Op κ} (hb : B ≤ 1) : p.compress B ≤ 1 :=
  (push_le hb p.V).trans (by rw [Matrix.mul_one]; exact p.contract)

/-- First sandwiched factor for the off-diagonal pairing (eq:coherent). -/
def first (B : Op κ) := sandwich p.pos (p.compress B)

/-- Pay one compressed projection's energy by its linear trace (eq:coherent). -/
lemma first_sq (B : Projectors A κ) (a : A) :
    sqF (p.first (B.E a)) ≤ tr (p.X*p.compress (B.E a)*p.X) :=
  sand_bound p.pos (p.compress_nn (B.pos a)) (p.compress_le (proj_le (orth B a)))

omit [DecidableEq κ] in
/-- Factor the post-measurement Gram matrix through the compressed projection (eq:coherent). -/
lemma gram_full {B : Op κ} (hb : Orth B) :
    (B*Y)ᴴ*(B*Y) = p.X*p.compress B*p.X := by
  rw [conjTranspose_mul,hb.star,← Matrix.mul_assoc,Matrix.mul_assoc Yᴴ B,hb.sq]
  have e := congrArg Matrix.conjTranspose p.factor
  rw [conjTranspose_mul,p.star] at e
  unfold compress
  simp only [Matrix.mul_assoc,p.factor]
  rw [← e]
  simp only [Matrix.mul_assoc]

/-- All first-factor energies together cost at most the original energy (eq:coherent). -/
theorem full_cost (B : Projectors A κ) :
    ∑ a, sqF (p.first (B.E a)) ≤ sqF Y := by
  refine (sum_le_sum fun a _ => p.first_sq B a).trans_eq ?_
  rw [← resolve_l B Y]
  exact sum_congr rfl fun a _ => by rw [sqF,dot,p.gram_full (orth B a)]

omit [DecidableEq κ] in
/-- Rewrite the weighted trace as the pairing of two sandwiched factors (eq:coherent). -/
lemma pairing {B : Op κ} (hb : Orth B) (Z : Op ι) :
    tr ((B*Y)ᴴ*(B*Y)*Z) = dot (p.first B) (sandwich p.pos Z) := by
  rw [p.gram_full hb,first,sand_dot p.pos (p.compress_nn (proj_pos hb)).posSemidef.isHermitian.eq]

end Polar

variable (C : Projectors P ι) {R D X : Op ι}

/-- Split the second cost into its diagonal leakage and off-diagonal collision terms. D is a
grouped projection (eq:coherent). -/
lemma second_cost (h : 0 ≤ X) (hr : Orth R) (hd : Orth D)
    (hc : D*pinch C X*D = pinch C X*D) :
    sqF (sandwich h (D*off C R*D)) ≤
      2*sqF (D*(off C R*pinch C X)*D) + 2*sqF (D*off C X*D) := by
  have he : D*off C R*(D*X*D) =
      D*(off C R*pinch C X)*D + D*off C R*(D*off C X*D) := by
    rw [show off C X = X-pinch C X from rfl,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub]
    rw [hc]
    simp only [Matrix.mul_assoc]
    abel
  refine (sand_block h hd (off_star C hr.star)).trans ?_
  rw [he]
  refine (plus_le ..).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
  rw [Matrix.mul_assoc]
  exact (proj_left hd _).trans (left (off_contraction C (proj_pos hr) (proj_le hr)) _)

#print axioms Polar.full_cost
#print axioms Polar.pairing
#print axioms second_cost
end MIPStar.GapFormal.HS
