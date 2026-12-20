import Connes.GapFormal.HarmonicPair

/-! costblock.tex eq:blockaux. Splitting matrix space into range and kernel. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)


omit [DecidableEq ι]
/-- Linear map compressing a matrix on both sides (eq:blockaux). -/
def clip (M : Op ι) : Op ι →ₗ[ℝ] Op ι where
  toFun X := M*X*M
  map_add' _ _ := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul]

/-- Evaluate the compression map (eq:blockaux). -/
lemma clip_apply (M X : Op ι) : clip M X = M*X*M := rfl

/-- The real matrix inner product is additive in its first argument (eq:blockaux). -/
lemma dot_addL (X Y Z : Op ι) : dot (X+Y) Z = dot X Z + dot Y Z := by
  rw [dot,dot,dot,conjTranspose_add,Matrix.add_mul,tr_add]

/-- The real matrix inner product is additive in its second argument (eq:blockaux). -/
lemma dot_addR (X Y Z : Op ι) : dot X (Y+Z) = dot X Y + dot X Z := by
  rw [dot,dot,dot,Matrix.mul_add,tr_add]

/-- Expand a difference in the first argument (eq:blockaux). -/
lemma dot_subL (X Y Z : Op ι) : dot (X-Y) Z = dot X Z - dot Y Z := by
  rw [dot,dot,dot,conjTranspose_sub,Matrix.sub_mul,tr_sub]

/-- Expand a difference in the second argument (eq:blockaux). -/
lemma dot_subR (X Y Z : Op ι) : dot X (Y-Z) = dot X Y - dot X Z := by
  rw [dot,dot,dot,Matrix.mul_sub,tr_sub]

/-- Hermitian compression is symmetric for the matrix inner product (eq:blockaux). -/
lemma clip_dot {M : Op ι} (m : Mᴴ = M) (X Y : Op ι) :
    dot (clip M X) Y = dot X (clip M Y) := by
  rw [dot,dot,clip_apply,clip_apply,conjTranspose_mul,conjTranspose_mul,m]
  simp only [Matrix.mul_assoc]
  rw [rotate M]
  simp only [Matrix.mul_assoc]

/-- Decompose into range and kernel for a symmetric linear map (eq:blockaux). -/
theorem split_space (R : Op ι →ₗ[ℝ] Op ι)
    (s : ∀ X Y, dot (R X) Y = dot X (R Y)) (B : Op ι) :
    ∃ X Y, R Y = 0 ∧ B = R X + Y := by
  have t : LinearMap.range R ⊔ LinearMap.ker R = ⊤ := by
    apply Submodule.eq_top_of_disjoint _ _ R.finrank_range_add_finrank_ker.ge
    rw [Submodule.disjoint_def]
    rintro Z ⟨X,rfl⟩ e
    apply Optimize.frobenius_zero
    rw [sqF,s,LinearMap.mem_ker.mp e]
    simp [dot,tr]
  have j : B ∈ LinearMap.range R ⊔ LinearMap.ker R := by rw [t]; trivial
  obtain ⟨_,⟨X,rfl⟩,Y,r,g⟩ := Submodule.mem_sup.mp j
  exact ⟨X,Y,LinearMap.mem_ker.mp r,g.symm⟩

#print axioms split_space
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
