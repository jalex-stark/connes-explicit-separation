module

public import Connes.Bands.Products
public import Connes.Move.Scale

@[expose] public section
/-!
# Disjoint copies of the ambient space

Reserve one copy indexed by none and one additional copy for each
retained vertex. Only the missing coordinates are used on each
additional copy. All estimates use the original trace denominator.
-/
namespace MIPStar.Connes.Padding

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} {J : Type} [Fintype J]

abbrev size (m : ℕ) (J : Type) [Fintype J] := Fintype.card (Option J × Fin m)

theorem size_pos [NeZero m] : NeZero (size m J) := ⟨Fintype.card_pos.ne'⟩

abbrev Column (m : ℕ) (J : Type) [Fintype J] := Matrix (Fin (size m J)) (Fin m) ℂ
abbrev Big (m : ℕ) (J : Type) [Fintype J] := CMatrix (size m J)

def slot (j : Option J) : Column m J := fun k i =>
  if k = Fintype.equivFin _ (j,i) then 1 else 0

theorem gram [DecidableEq J] (i j : Option J) :
    (slot i)ᴴ * slot j = if i = j then (1 : CMatrix m) else 0 := by
  ext k l
  change (∑ p, star (slot i p k) * slot j p l) = _
  rw [Finset.sum_eq_single (Fintype.equivFin _ (i,k))]
  · by_cases h : i = j <;> simp [slot,h,Matrix.one_apply]
  · intro p _ hp
    simp [slot,hp]
  · simp

theorem full (i : Option J) : (slot i)ᴴ * slot i = (1 : CMatrix m) := by
  classical
  rw [gram,ite_eq_left rfl]

theorem away {i j : Option J} (h : i ≠ j) : (slot i)ᴴ * slot j = (0 : CMatrix m) := by
  classical
  rw [gram,ite_eq_right h]

abbrev L (m : ℕ) (J : Type) [Fintype J] : Column m J := slot none

theorem basic : (L m J)ᴴ * L m J = 1 := full _

def lift : CMatrix m →ₗ[ℂ] Big m J where
  toFun X := L m J * X * (L m J)ᴴ
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' r X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

def pull : Big m J →ₗ[ℂ] CMatrix m where
  toFun X := (L m J)ᴴ * X * L m J
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' r X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem push (X : CMatrix m) : lift (J := J) X = L m J * X * (L m J)ᴴ := rfl
theorem crop (X : Big m J) : pull X = (L m J)ᴴ * X * L m J := rfl

theorem pull_lift (X : CMatrix m) : pull (lift (J := J) X) = X := by
  rw [crop,push,← Matrix.mul_assoc,← Matrix.mul_assoc,basic,Matrix.one_mul,
    Matrix.mul_assoc,basic,Matrix.mul_one]

theorem lift_mul (X Y : CMatrix m) : lift (J := J) (X*Y) = lift X * lift Y := by
  rw [push,push,push, Matrix.mul_assoc _ (L m J)ᴴ,
    ← Matrix.mul_assoc (L m J)ᴴ,← Matrix.mul_assoc (L m J)ᴴ,basic,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem lift_star (X : CMatrix m) : lift (J := J) (star X) = star (lift X) := by
  rw [push,push,Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem lift_proj {P : CMatrix m} (h : IsStarProjection P) :
    IsStarProjection (lift (J := J) P) :=
  ⟨by rw [IsIdempotentElem,←lift_mul,h.isIdempotentElem.eq],
    by rw [IsSelfAdjoint,←lift_star,h.isSelfAdjoint.star_eq]⟩

end
end MIPStar.Connes.Padding
