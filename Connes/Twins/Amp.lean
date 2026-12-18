module

public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §5, contractivity of the amplified channel. Every matrix level
of the amplification is a permutation of a larger matrix level of the
original channel. The proof uses only complete positivity and unitality. -/

namespace MIPStar.Connes.Twins

open ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d n : ℕ}

abbrev Index (n d : ℕ) := Σ _i : Fin n, Fin d
abbrev Full (n d : ℕ) := Matrix (Index n d) (Index n d) ℂ

def block (Z : Full n d) (i j : Fin n) : CMatrix d :=
  fun a b => Z ⟨i, a⟩ ⟨j, b⟩

def assemble (Z : Fin n → Fin n → CMatrix d) : Full n d :=
  fun a b => Z a.1 b.1 a.2 b.2

theorem block_assemble (Z : Fin n → Fin n → CMatrix d) (i j : Fin n) :
    block (assemble Z) i j = Z i j := rfl

theorem assemble_block (Z : Full n d) : assemble (block Z) = Z := rfl

theorem block_one (i j : Fin n) :
    block (1 : Full n d) i j = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    ext a b
    simp [block, Matrix.one_apply]
  · ext a b
    simp [block, he]

/-- Apply the same linear map on every rectangle of a block matrix. -/
noncomputable def amp (n : ℕ) (F : CMatrix d →ₗ[ℂ] CMatrix d) :
    Full n d →ₗ[ℂ] Full n d where
  toFun Z := assemble (fun i j => F (block Z i j))
  map_add' X Y := by
    have hb (i j) : block (X + Y) i j = block X i j + block Y i j := rfl
    ext i j
    simp only [assemble, hb, map_add, Matrix.add_apply]
  map_smul' r X := by
    have hb (i j) : block (r • X) i j = r • block X i j := rfl
    ext i j
    simp only [assemble, hb, map_smul, RingHom.id_apply, Matrix.smul_apply]

theorem block_amp (F : CMatrix d →ₗ[ℂ] CMatrix d) (Z : Full n d) (i j : Fin n) :
    block (amp n F Z) i j = F (block Z i j) := rfl

theorem amp_one (n : ℕ) (F : CMatrix d →ₗ[ℂ] CMatrix d) (hF : F 1 = 1) :
    amp n F 1 = 1 := by
  suffices h : block (amp n F 1) = block 1 from congrArg assemble h
  funext i j
  rw [block_amp, block_one]
  split <;> simp [hF]

/-- Exchange the two outer indices of the iterated matrix amplification. -/
noncomputable def regroup (k n d : ℕ) :
    CStarMatrix (Fin k) (Fin k) (Full n d) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin k × Fin n) (Fin k × Fin n) (CMatrix d) where
  toFun X := CStarMatrix.ofMatrix (fun i j => block (X i.1 j.1) i.2 j.2)
  invFun X := CStarMatrix.ofMatrix (fun i j => assemble (fun a b => X (i, a) (j, b)))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl
  map_mul' X Y := by
    apply CStarMatrix.ext
    intro i j
    change block (∑ r, X i.1 r * Y r j.1) i.2 j.2 =
      ∑ r : Fin k × Fin n, block (X i.1 r.1) i.2 r.2 * block (Y r.1 j.1) r.2 j.2
    ext a b
    simp only [block, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma,
      Fintype.sum_prod_type]

set_option maxHeartbeats 600000 in
/-- The amplified operator is contractive in the actual operator norm. -/
theorem amp_norm_le (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1) (Z : Full n d) :
    ‖amp n F.toLinearMap Z‖ ≤ ‖Z‖ := by
  letI : CStarAlgebra (Full n d) := {}
  let G : Full n d →CP Full n d := {
    toLinearMap := amp n F.toLinearMap
    map_cstarMatrix_nonneg' := by
      intro k X hX
      have hx := map_nonneg (regroup k n d) hX
      have hp := F.map_cstarMatrix_nonneg ((regroup k n d) X) hx
      have hq := map_nonneg (regroup k n d).symm hp
      exact hq
  }
  have hg : G 1 = 1 := amp_one n F.toLinearMap hF
  exact completelyPositiveMap_norm_le G hg Z

#print axioms amp_norm_le

end MIPStar.Connes.Twins
