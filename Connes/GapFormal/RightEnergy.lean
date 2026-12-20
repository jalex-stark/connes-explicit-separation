import Connes.GapFormal.PolarCosts

/-! Dinur/paper/costflow.tex eq:rightenergy. A lower bound on the
energy with an arbitrary Hermitian action on the other side. The
polar contraction avoids padding either of the two spaces. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]


variable [DecidableEq ι] {Y : Matrix κ ι ℂ} (p : Polar Y) {U : Op ι} {V : Op κ}

namespace Polar

/-- Express the adjoint through the polar factorization (eq:rightenergy). -/
lemma starred : p.X*p.Vᴴ = Yᴴ := by
  have a := congrArg Matrix.conjTranspose p.factor
  rwa [conjTranspose_mul,p.star] at a

/-- Multiply out the compressed opposite action (eq:rightenergy). -/
lemma press (V : Op κ) : p.X*p.compress V = Yᴴ*V*p.V := by
  rw [compress,← Matrix.mul_assoc,← Matrix.mul_assoc,p.starred]

/-- Bound the compressed squared norm by that of the opposite action (eq:rightenergy). -/
lemma second (hv : Vᴴ = V) :
    sqF (sandwich p.pos (p.compress V)) ≤ sqF (V*Y) := by
  have h : (p.compress V)ᴴ = p.compress V := by
    rw [compress,conjTranspose_mul,conjTranspose_mul,hv,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have e := left p.contract (Yᴴ*V)
  rw [← adj (Yᴴ*V),conjTranspose_mul,hv,conjTranspose_conjTranspose] at e
  rw [sand_sq _ h,Matrix.mul_assoc _ p.X (p.compress V),p.press]
  refine le_trans ?_ ((tr_sq_le _).trans e)
  rw [← Matrix.mul_assoc,cycle]
  simp only [Matrix.mul_assoc]
  exact le_rfl

/-- Identify the cross term under polar compression (eq:rightenergy). -/
lemma paired (hu : Uᴴ = U) (V : Op κ) :
    dot (sandwich p.pos U) (sandwich p.pos (p.compress V)) = dot (Y*U) (V*Y) := by
  rw [sand_dot _ hu,dot,conjTranspose_mul,hu]
  have a : p.X*p.compress V*p.X = Yᴴ*V*Y := by
    rw [p.press,Matrix.mul_assoc _ p.V p.X,p.factor]
  rw [Matrix.mul_assoc _ p.X (p.compress V),rotate (p.X*U),
    ← Matrix.mul_assoc,a,rotate _ U]
  simp only [Matrix.mul_assoc]

/-- Bound the one-step energy deficit by the squared difference of the two actions
(eq:rightenergy). -/
theorem right_energy (hu : Uᴴ = U) (hv : Vᴴ = V) :
    sqF (Y*U) - tr (p.X*U*p.X*U) ≤ sqF (Y*U-V*Y) := by
  have a := sqF_nn (sandwich p.pos U - sandwich p.pos (p.compress V))
  rw [diff,p.paired hu,sand_sq _ hu] at a
  rw [diff]
  linarith only [a,p.second hv]

end Polar

#print axioms Polar.right_energy
end MIPStar.GapFormal.HS
