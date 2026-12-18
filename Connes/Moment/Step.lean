module

public import Connes.MatrixSupport.Trace
public import Connes.MatrixSupport.Spectral
public import Connes.Moment.Clip
public import Connes.Moment.Basic

/-!
# The uniform square-sum estimate

Applying a putative bound B to the entire family of remainders, now
indexed by the sign cube, improves the bound to 2b + 3B/8. Here b
bounds the energy on self-adjoint operator contractions. Take the
infimum over the nonempty set of bounds to remove every dimension
dependence.
-/

@[expose] public section
namespace MIPStar.Connes.Moment
open MIPStar.Connes.MatrixSupport

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

universe u

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {T : CMatrix d →ₗ[ℂ] CMatrix d}
variable {B b r : ℝ} {ι : Type u} [Fintype ι]

def Small (U : Fin h → UnitaryMatrix d) (T : CMatrix d →ₗ[ℂ] CMatrix d) (b : ℝ) : Prop :=
  ∀ A, IsSelfAdjoint A → matrixOpNorm A ≤ 1 → matrixCoordinateEnergy U (T A) ≤ b

theorem split (s : Small U T b) {A : CMatrix d} :
    matrixCoordinateEnergy U (T A) ≤ 2*b + 2*matrixCoordinateEnergy U (T (tail A)) := by
  let Y := cfc (realNormClamp 1) A
  have hy : IsSelfAdjoint Y := IsSelfAdjoint.cfc
  have hp : matrixOpNorm Y ≤ 1 := norm_cfc_le zero_le_one
    (fun t _ => realNormClamp_norm_le _ zero_le_one t)
  have he := matrixIntertwiningEnergy_add_le d U U (T Y) (T (tail A))
  rw [← map_add,show Y + tail A = A by unfold Y tail; abel] at he
  simp only [matrixIntertwiningEnergy_eq_coordinate] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (s _ hy hp) (by norm_num)) le_rfl)

theorem Bound.improve [NeZero d] (g : Bound.{u} U T B) (s : Small U T b) :
    Bound.{u} U T (2*b+3/8*B) := by
  intro ι _ X h hu
  classical
  let N : ℝ := Fintype.card (ι → Bool)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let Y := fun ε => tail (finiteSignSum X ε)
  have he : (∑ ε, matrixCoordinateEnergy U (T (Y ε))) ≤ N * (3/16) * B :=
    g.scale Y (fun ε => (self_adjoint h ε).sub IsSelfAdjoint.cfc)
      (by positivity) (tail_total h hu)
  have hd := Finset.sum_le_sum (s := Finset.univ)
    fun ε => fun _ => split s (A := finiteSignSum X ε)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    ← Fintype.card_mul_expect (fun ε => matrixCoordinateEnergy U (T (finiteSignSum X ε))),
    matrixSignSum_expect_map_energy] at hd
  apply le_of_mul_le_mul_left _ hn
  exact hd.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))).trans_eq
    (by unfold N; ring))

theorem Bound.nonneg (g : Bound.{u} U T B) : 0 ≤ B := by
  have he := g (fun _ : ULift.{u} Unit => 0) (fun _ => by exact star_zero _) (by simp)
  exact (Finset.sum_nonneg fun _ _ => matrixCoordinateEnergy_nonneg _ _).trans he

variable [NeZero d] [NeZero h]

theorem uniform (s : Small U T b) : Bound.{u} U T (16/5*b) := by
  let S : Set ℝ := {B | Bound.{u} U T B}
  have hne : S.Nonempty := ⟨_,initial U T⟩
  have hb : BddBelow S := ⟨0,fun _ h => Bound.nonneg h⟩
  have hi : Bound.{u} U T (sInf S) :=
    fun X hx hu => le_csInf hne (fun _ h => (show Bound.{u} U T _ from h) X hx hu)
  have hf : sInf S ≤ 2*b+3/8*sInf S := csInf_le hb (hi.improve s)
  intro ι _ X hx hu
  exact (hi X hx hu).trans (by linarith only [hf])

theorem square_sum (s : Small U T b) (X : ι → CMatrix d)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hr : 0 < r)
    (hs : (∑ i, X i * X i) ≤ r • (1 : CMatrix d)) :
    (∑ i, matrixCoordinateEnergy U (T (X i))) ≤ r * (16/5*b) :=
  Bound.scale (uniform s) X hx hr hs

end MIPStar.Connes.Moment
