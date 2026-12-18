module

public import Connes.Move.Gram

@[expose] public section
/-! FINITE2.md §7. The unitalization of the transported corner acts by scalars
on the unused coordinates. For its algebra laws one only needs membership of ZZ*. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {n m : ℕ} {Z : Matrix (Fin m) (Fin n) ℂ}
    {D : StarSubalgebra ℂ (CMatrix m)}

/-- The algebra Z*DZ + ℂ1. For a partial isometry this is the transported
corner together with scalars on the complementary projection. -/
def moved (hd : Z * Zᴴ ∈ D) : StarSubalgebra ℂ (CMatrix n) where
  carrier := {x | ∃ y ∈ D, ∃ a : ℂ, x = Zᴴ*y*Z + a • (1 : CMatrix n)}
  algebraMap_mem' a := by
    refine ⟨0,D.zero_mem,a,?_⟩
    simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,Algebra.algebraMap_eq_smul_one]
  add_mem' := by
    rintro _ _ ⟨x,hx,a,rfl⟩ ⟨y,hy,b,rfl⟩
    refine ⟨x+y,D.add_mem hx hy,a+b,?_⟩
    rw [Matrix.mul_add,Matrix.add_mul,add_smul,add_add_add_comm]
  mul_mem' := by
    rintro _ _ ⟨x,hx,a,rfl⟩ ⟨y,hy,b,rfl⟩
    refine ⟨x*(Z*Zᴴ)*y + b • x + a • y,D.add_mem
      (D.add_mem (D.mul_mem (D.mul_mem hx hd) hy) (D.smul_mem hx b)) (D.smul_mem hy a),
      a*b,?_⟩
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul a,Matrix.one_mul,smul_add,smul_smul]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.mul_assoc,add_assoc]
  star_mem' := by
    rintro _ ⟨x,hx,a,rfl⟩
    refine ⟨xᴴ,Block.mem_adj hx,star a,?_⟩
    rw [star_add,star_smul,star_one,star_eq_conjTranspose]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem pull_mem (hd : Z * Zᴴ ∈ D) {x : CMatrix m} (hx : x ∈ D) :
    Zᴴ * x * Z ∈ moved hd := ⟨x,hx,0,by rw [zero_smul,add_zero]⟩

theorem push_mem {hd : Z * Zᴴ ∈ D} {x : CMatrix n} (hx : x ∈ moved hd) :
    Z * x * Zᴴ ∈ D := by
  obtain ⟨y,hy,a,rfl⟩ := hx
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  have h := D.mul_mem (D.mul_mem hd hy) hd
  exact D.add_mem (by simpa only [Matrix.mul_assoc] using h) (D.smul_mem hd a)

#print axioms moved
#print axioms pull_mem
#print axioms push_mem

end
end MIPStar.Connes.Move
