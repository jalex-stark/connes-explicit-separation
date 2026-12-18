module

public import Connes.MatrixSupport.Spectral
public import Connes.Moment.Clip
public import Connes.ATCutCost.Basic

/-!
# The uniform square-sum estimate

Applying a putative bound B to the entire family of remainders, now
indexed by the sign cube, improves the bound to 2b + 3B/8. Here b
bounds the squared Hilbert–Schmidt norm of T on self-adjoint operator contractions. Take the
infimum over the nonempty set of bounds to remove every dimension
dependence.
-/

@[expose] public section
namespace MIPStar.Connes.ATCutCost
open MIPStar.Connes.MatrixSupport

open AltPort
open Moment (tail tail_total self_adjoint)
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

universe u

variable {d : ℕ} {T : CMatrix d →ₗ[ℂ] CMatrix d}
variable {B b r : ℝ} {ι : Type u} [Fintype ι]

def Small (T : CMatrix d →ₗ[ℂ] CMatrix d) (b : ℝ) : Prop :=
  ∀ A, IsSelfAdjoint A → matrixOpNorm A ≤ 1 → hsNorm (T A)^2 ≤ b

theorem split (s : Small T b) {A : CMatrix d} :
    hsNorm (T A)^2 ≤ 2*b + 2*hsNorm (T (tail A))^2 := by
  let Y := cfc (realNormClamp 1) A
  have hy : IsSelfAdjoint Y := IsSelfAdjoint.cfc
  have hp : matrixOpNorm Y ≤ 1 := norm_cfc_le zero_le_one
    (fun t _ => realNormClamp_norm_le _ zero_le_one t)
  have he := hsNorm_add_le (T Y) (T (tail A))
  rw [← map_add,show Y + tail A = A by unfold Y tail; abel] at he
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) he 2,s Y hy hp,
    sq_nonneg (hsNorm (T Y)-hsNorm (T (tail A)))]

theorem Bound.improve [NeZero d] (g : Bound.{u} T B) (s : Small T b) :
    Bound.{u} T (2*b+3/8*B) := by
  intro ι _ X h hu
  classical
  let N : ℝ := Fintype.card (ι → Bool)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let Y := fun ε => tail (finiteSignSum X ε)
  have he : (∑ ε, hsNorm (T (Y ε))^2) ≤ N * (3/16) * B :=
    g.scale Y (fun ε => (self_adjoint h ε).sub IsSelfAdjoint.cfc)
      (by positivity) (tail_total h hu)
  have hm (ε : ι → Bool) : T (finiteSignSum X ε) = finiteSignSum (fun i => T (X i)) ε :=
    finiteSignSum_map (T.restrictScalars ℝ) X ε
  have hd := Finset.sum_le_sum (s := Finset.univ)
    fun ε => fun _ => split s (A := finiteSignSum X ε)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    ← Fintype.card_mul_expect (fun ε => hsNorm (T (finiteSignSum X ε))^2),
    show (𝔼 ε : ι → Bool, hsNorm (T (finiteSignSum X ε))^2) = ∑ i, hsNorm (T (X i))^2
      by simp only [hm,matrixSignSum_expect_hsNorm_sq]] at hd
  apply le_of_mul_le_mul_left _ hn
  exact hd.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))).trans_eq
    (by unfold N; ring))

theorem Bound.nonneg (g : Bound.{u} T B) : 0 ≤ B := by
  have he := g (fun _ : ULift.{u} Unit => 0) (fun _ => by exact star_zero _) (by simp)
  exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans he

variable [NeZero d]

theorem uniform (s : Small T b) : Bound.{u} T (16/5*b) := by
  let S : Set ℝ := {B | Bound.{u} T B}
  have hne : S.Nonempty := ⟨_,initial T⟩
  have hb : BddBelow S := ⟨0,fun _ h => Bound.nonneg h⟩
  have hi : Bound.{u} T (sInf S) :=
    fun X hx hu => le_csInf hne (fun _ h => (show Bound.{u} T _ from h) X hx hu)
  have hf : sInf S ≤ 2*b+3/8*sInf S := csInf_le hb (hi.improve s)
  intro ι _ X hx hu
  exact (hi X hx hu).trans (by linarith only [hf])

theorem square_sum (s : Small T b) (X : ι → CMatrix d)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hr : 0 < r)
    (hs : (∑ i, X i * X i) ≤ r • (1 : CMatrix d)) :
    (∑ i, hsNorm (T (X i))^2) ≤ r * (16/5*b) :=
  Bound.scale (uniform s) X hx hr hs

end MIPStar.Connes.ATCutCost
