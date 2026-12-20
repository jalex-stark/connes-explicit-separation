import Connes.GapFormal.JointPenalty

/-! Operator order used in Dinur/paper/costweighted.tex eq:bothC
and eq:jointM. The real quadratic forms are tested on every vector. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable {R S : Op ι}

/-- A Hermitian operator is positive if its real quadratic forms are nonnegative (eq:bothC). -/
lemma from_forms (h : Rᴴ = R) (g : ∀ u, 0 ≤ ip u (R *ᵥ u)) : 0 ≤ R := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h
  intro u
  refine Complex.nonneg_iff.mpr ⟨g u,?_⟩
  have e : star u ⬝ᵥ R *ᵥ u = star (star u ⬝ᵥ R *ᵥ u) := by
    calc
      _ = star (star (R *ᵥ u) ⬝ᵥ u) := star_dotProduct ..
      _ = _ := by rw [star_mulVec,h,← dotProduct_mulVec]
  have d := congrArg Complex.im e
  rw [Complex.star_def,Complex.conj_im] at d
  linarith

/-- Compare Hermitian operators by testing all quadratic forms (eq:bothC). -/
lemma form_le (h : Rᴴ = R) (k : Sᴴ = S)
    (g : ∀ u, ip u (R *ᵥ u) ≤ ip u (S *ᵥ u)) : R ≤ S := by
  apply sub_nonneg.mp
  apply from_forms (by rw [conjTranspose_sub,k,h])
  intro u
  rw [sub_mulVec,ip_sub_r]
  exact sub_nonneg.mpr (g u)

/-- Operator order implies order of the real quadratic forms (eq:bothC). -/
lemma to_forms (h : R ≤ S) (u : ι → ℂ) : ip u (R *ᵥ u) ≤ ip u (S *ᵥ u) := by
  have e := (Complex.nonneg_iff.mp
    ((sub_nonneg.mpr h).posSemidef.dotProduct_mulVec_nonneg u)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at e
  exact sub_nonneg.mp e

variable [DecidableEq ι]

/-- The quadratic form of a Hermitian square is a squared norm (eq:bothC). -/
lemma form_sq (h : Rᴴ = R) (u : ι → ℂ) : ip u (R^2 *ᵥ u) = N₂ (R *ᵥ u) := by
  rw [sq_gram,Bridge.gram,h,pow_two]

/-- The square of a Hermitian operator is positive (eq:bothC). -/
lemma sq_pos (h : Rᴴ = R) : 0 ≤ R^2 :=
  (HS.gram_nn R).trans_eq (by rw [h,pow_two])

omit [DecidableEq ι] in
/-- Conjugation preserves positive semidefiniteness (eq:bothC). -/
lemma sand_nn (h : 0 ≤ R) (A : Op ι) : 0 ≤ Aᴴ*R*A :=
  (h.posSemidef.conjTranspose_mul_mul_same A).nonneg

omit [DecidableEq ι] in
/-- A Hermitian sandwich preserves positive semidefiniteness (eq:bothC). -/
lemma self_nn (h : 0 ≤ R) (hs : Sᴴ = S) : 0 ≤ S*R*S := by
  simpa only [hs] using sand_nn h S

/-- Squaring a positive contraction can only decrease it (eq:bothC). -/
lemma sq_contr (h : 0 ≤ R) (hu : R ≤ 1) : R^2 ≤ R := by
  have he := ((Commute.one_right R).sub_right (Commute.refl R)).mul_nonneg h
    (sub_nonneg.mpr hu)
  rw [Matrix.mul_sub,Matrix.mul_one,← pow_two] at he
  exact sub_nonneg.mp he

#print axioms from_forms
#print axioms form_le
#print axioms sq_contr
end Channel
end MIPStar.GapFormal.ScalePrice
