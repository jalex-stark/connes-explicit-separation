import Connes.GapFormal.HarmonicOffset

/-! costweighted.tex eq:deduct. Vanishing contributions at zero denominators. -/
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

variable (l : E*X = E*H*E) (m : X*E = E*H*E)
  (z : D*Y = D*H*D) (w : Y*D = D*H*D)


include h in
/-- A zero positive sandwich forces the corresponding matrix product to vanish (eq:deduct). -/
lemma null_pull {T : Op ι} (s : Tᴴ*H*T = 0) : Tᴴ*H = 0 := by
  have c : root h * T = 0 := by
    apply Optimize.frobenius_zero
    rw [sqF,dot,conjTranspose_mul,root_star,Matrix.mul_assoc,← Matrix.mul_assoc (root h),
      root_sq,← Matrix.mul_assoc,s]
    simp [tr]
  have g := congrArg Matrix.conjTranspose c
  rw [conjTranspose_mul,root_star,conjTranspose_zero] at g
  rw [← root_sq h,← Matrix.mul_assoc,g,Matrix.zero_mul]

include h e l in
/-- Zero eigenvalue blocks of the pinching annihilate the projected input (eq:deduct). -/
lemma null_basis (i : ι) (v : eig a i = 0) : (basis a).E i * E * H = 0 := by
  have g : (E*(basis a).E i)ᴴ * H * (E*(basis a).E i) = 0 := by
    rw [conjTranspose_mul,(orth _ _).star,e.star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E H _,← Matrix.mul_assoc (E*H),← l,Matrix.mul_assoc E X ((basis a).E i),
      eig_mul,v,zero_smul,Matrix.mul_zero,Matrix.mul_zero]
  have r := null_pull h g
  rwa [conjTranspose_mul,(orth _ _).star,e.star] at r

include h e l in
/-- The left leakage block vanishes on the singular left axis (eq:deduct). -/
lemma null_left (i j : ι) (v : eig a i = 0) :
    Block.tile a b (Block.leak H E D) i j = 0 := by
  simp only [Block.tile,Block.leak,← Matrix.mul_assoc,null_basis a h e l i v,Matrix.zero_mul]

include h d z in
/-- The reversed leakage block vanishes on the singular right axis (eq:deduct). -/
lemma null_right (i j : ι) (v : eig b j = 0) :
    Block.tile a b (Block.leak H D E)ᴴ i j = 0 := by
  have g := congrArg Matrix.conjTranspose (null_left (D:=E) b a h d z j i v)
  simp only [Block.tile,conjTranspose_mul,(orth _ _).star,conjTranspose_zero,
    Matrix.mul_assoc] at g ⊢
  exact g

#print axioms null_left
#print axioms null_right
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
