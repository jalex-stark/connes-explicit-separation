import Connes.GapFormal.BlockFunctional

/-! costramp.tex eq:bessel. Schur complement proof of the Bessel
bound, working directly with the pinching's Moore-Penrose inverse. -/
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

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

include h in
/-- Compress a generalized inverse by a dominated operator (eq:bessel). -/
lemma schur {C : Op ι} (r : Cᴴ = C) (s : C*H*C = C) : H*C*H ≤ H := by
  have p := HS.push_le h (1-C*H)
  simp only [Matrix.mul_zero,Matrix.zero_mul,conjTranspose_sub,conjTranspose_one,
    conjTranspose_mul,h.posSemidef.isHermitian.eq,r,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul] at p
  have t : H*C*H*(C*H) = H*C*H := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc H C H,Matrix.mul_assoc H _ C,
      s,Matrix.mul_assoc]
  rw [t,← Matrix.mul_assoc H C H] at p
  exact sub_nonneg.mp (by simpa only [sub_self,sub_zero] using p)

include e in
/-- Restrict the generalized inverse to one pinching block (eq:bessel). -/
lemma inner_gen (k : E*X = E*H*E) (l : E*X = X*E) :
    E * pinv a * E * H * (E * pinv a * E) = E * pinv a * E := by
  have m : E * pinv a = pinv a * E := fc_reduce a l (fun x => x⁻¹)
  have w : E * pinv a * E = E * pinv a := by
    rw [Matrix.mul_assoc,← m,← Matrix.mul_assoc,e.sq]
  calc
    _ = E * pinv a * (E*H*E) * pinv a * E := by simp only [Matrix.mul_assoc]
    _ = E * pinv a * E := by
      rw [← k,← Matrix.mul_assoc,w,Matrix.mul_assoc E,Matrix.mul_assoc E,pinv_gen,w]

include h e in
/-- Apply the Schur bound to the block entering the inverse weight (eq:bessel). -/
lemma block_schur (k : E*X = E*H*E) (l : E*X = X*E) (T : Op ι) :
    (E*H*T)ᴴ*pinv a*(E*H*T) ≤ Tᴴ*H*T := by
  have p := schur h (C := E*pinv a*E)
    (by rw [conjTranspose_mul,conjTranspose_mul,e.star,pinv_herm,Matrix.mul_assoc])
    (inner_gen a e k l)
  simpa only [conjTranspose_mul,h.posSemidef.isHermitian.eq,e.star,Matrix.mul_assoc]
    using HS.push_le p T

#print axioms block_schur
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
