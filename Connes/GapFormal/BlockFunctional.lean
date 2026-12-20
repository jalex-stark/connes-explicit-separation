import Connes.GapFormal.BlockBalance

/-! costramp.tex, eq:rampdist. Functional calculus with degeneracy and singular pinched blocks. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

/-- An operator commuting with the input commutes with its spectral functions (eq:rampdist). -/
lemma fc_reduce {D : Op ι} (k : D*X = X*D) (f : ℝ → ℝ) :
    D * fc a f = fc a f * D := by
  apply BridgeWalsh.proj_ext (basis a)
  intro i
  have g : (fc a f * D) * (basis a).E i =
      f (eig a i) • (D * (basis a).E i) := by
    have r := fc_point a f (Y := (D * (basis a).E i)ᴴ) (a := eig a i) (by
      rw [conjTranspose_mul,(orth (basis a) i).star,Matrix.mul_assoc]
      have c := congrArg Matrix.conjTranspose k
      simp only [conjTranspose_mul,a.posSemidef.isHermitian.eq] at c
      rw [← c,← Matrix.mul_assoc,mul_eig,Matrix.smul_mul])
    have t := congrArg Matrix.conjTranspose r
    rw [conjTranspose_mul,fc_herm,conjTranspose_conjTranspose,conjTranspose_smul,
      star_trivial,conjTranspose_conjTranspose,← Matrix.mul_assoc] at t
    exact t
  rw [g,Matrix.mul_assoc]
  change D * (act a (f ∘ eig a) * (basis a).E i) = _
  rw [act_mul,Matrix.mul_smul]
  rfl

/-- The spectral generalized inverse is Hermitian (eq:rampdist). -/
lemma pinv_herm : (pinv a)ᴴ = pinv a := act_hermitian a _

/-- The spectral inverse satisfies its generalized inverse identity (eq:rampdist). -/
lemma pinv_gen : pinv a * X * pinv a = pinv a := by
  have l : (fun i => (eig a i)⁻¹) * eig a * (fun i => (eig a i)⁻¹) =
      (fun i => (eig a i)⁻¹) := by
    ext i
    simp only [Pi.mul_apply]
    by_cases d : eig a i = 0
    · simp [d]
    rw [inv_mul_cancel₀ d,one_mul]
  have e := congrArg (act a) l
  rw [map_mul,map_mul,act_eig] at e
  exact e

#print axioms fc_reduce
#print axioms pinv_gen
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
