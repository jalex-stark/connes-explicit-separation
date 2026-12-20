import Connes.GapFormal.DiagonalOrder
import Connes.GapFormal.SuccessBound

/-! Dinur/paper/costdecode.tex sec:label. The fallback can only
contribute on the one-half eigenspace, even for non-projective T. -/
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

variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))
namespace Player
variable (m : Player S f)

open BridgeLift
/-- Difference of the dual and the fallback price (sec:label). -/
def diff := m.Z - (1/2:ℝ) • (1:Op ι)

/-- The fallback effect annihilates this difference (sec:label). -/
lemma kill : m.T₀ * m.diff = 0 := by
  rw [diff,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,m.fallback_action,sub_self]

/-- Bound the dual square after multiplying on both sides by the difference (sec:label). -/
lemma cap_diff : m.diff*m.Z^2*m.diff ≤ m.diff*1*m.diff := by
  have h : m.diffᴴ = m.diff := (sub_nonneg.mpr m.fallback).posSemidef.isHermitian.eq
  rw [m.square,Matrix.mul_assoc,Matrix.add_mul,Matrix.smul_mul,m.kill,smul_zero,
    add_zero,← Matrix.mul_assoc]
  exact sandwich_le m.good_le h

/-- The fallback puts every dual eigenvalue above or at one half (sec:label). -/
lemma eigen_lower (i : ι) : 1/2 ≤ eig m.Z_pos i :=
  spectrum_lower _ _ m.fallback _

/-- Every dual eigenvalue is at most one (sec:label). -/
lemma eigen_upper (i : ι) : eig m.Z_pos i ≤ 1 := by
  let z := eig m.Z_pos
  let d := z - (1/2:ℝ) • (1:ι → ℝ)
  have p : act m.Z_pos (d*z^2*d) ≤ act m.Z_pos (d*1*d) := by
    simp only [d,z,map_mul,map_sub,map_pow,map_smul,map_one,act_eig]
    exact m.cap_diff
  have q := reflect_le _ _ _ p i
  change (z i-(1/2:ℝ)*1)*(z i)^2*(z i-1/2*1) ≤
    (z i-1/2*1)*1*(z i-1/2*1) at q
  change z i ≤ 1
  by_contra! e
  nlinarith only [q,mul_pos (show 0 < (z i-1/2)^2 by
    exact sq_pos_of_pos (by linarith)) (show 0 < (z i)^2-1 by nlinarith)]

/-- The dual is bounded by the identity (sec:label). -/
theorem Z_le : m.Z ≤ 1 := by
  simpa only [act_eig,map_one] using act_mono m.Z_pos
    (show eig m.Z_pos ≤ 1 from m.eigen_upper)

/-- The complement of the dual is positive (sec:label). -/
lemma H_pos : 0 ≤ m.H := sub_nonneg.mpr m.Z_le
/-- The complement is bounded by every label failure (sec:label). -/
lemma H_le (a : A) : m.H ≤ missLabel S f a := sub_le_sub_left (m.lower (some a)) _

end Player
#print axioms Player.Z_le
#print axioms Player.H_le
end Grove
end MIPStar.GapFormal.ScalePrice
