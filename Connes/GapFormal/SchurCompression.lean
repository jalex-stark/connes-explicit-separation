import Connes.GapFormal.GroveEstimate

/-! Dinur/paper/costgrove.tex, opposite mean. A completed square
handles the inverse comparison also when the smaller operand is singular. -/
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

variable {D Y X : Op ι}

/-- Compress a Hermitian generalized inverse by a dominated positive operator (sec:grove). -/
theorem compress_order (h : 0 ≤ X) (k : X ≤ D) (e : Yᴴ = Y) (g : Y*D*Y = Y) :
    X*Y*X ≤ X := by
  have a := sand_nn h (1-Y*X)
  have b := sand_nn (sub_nonneg.mpr k) (Y*X)
  have p := add_nonneg a b
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,e,
    h.posSemidef.isHermitian.eq] at p
  apply sub_nonneg.mp
  refine p.trans_eq ?_
  have q : X*Y*D*(Y*X) = X*Y*X := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D,← Matrix.mul_assoc Y,← Matrix.mul_assoc Y D,g]
  calc
    _ = X- X*Y*X - X*Y*X + X*Y*D*(Y*X) := by noncomm_ring
    _ = _ := by rw [q,sub_add_cancel]

variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))
namespace Player
variable (m : Player S f)

open BridgeLift

/-- The spectral reciprocal is an inverse of the dual (sec:grove). -/
lemma inverse_Z : m.invZ*m.Z = 1 := by
  let d : ℝ → ℝ := fun x => 1/x
  have h : fc m.Z_pos d * fc m.Z_pos id = 1 := by
    rw [← map_mul,← map_one (fc m.Z_pos)]
    change act m.Z_pos ((d*id) ∘ eig m.Z_pos) = act m.Z_pos 1
    apply congrArg
    funext i
    change 1/eig m.Z_pos i*eig m.Z_pos i = 1
    exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) (m.eigen_lower i)))
  rw [fc_id] at h
  exact h

/-- Bound the prediction sandwich of the residual by the prediction failure product (sec:grove). -/
theorem compression (a : A) :
    prediction S f a * m.W * prediction S f a ≤ missLabel S f a * prediction S f a := by
  have h := compress_order (prediction_pos S f a)
    (show prediction S f a ≤ m.Z from m.lower (some a))
    (show m.invZᴴ = m.invZ from fc_herm _ _) (by rw [inverse_Z,Matrix.one_mul])
  refine (sandwich_le m.inverse_cap
    (prediction_pos S f a).posSemidef.isHermitian.eq).trans ?_
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,missLabel,Matrix.sub_mul,Matrix.one_mul]
  exact sub_le_sub h le_rfl

end Player
#print axioms compress_order
#print axioms Player.compression
end Grove
end MIPStar.GapFormal.ScalePrice
