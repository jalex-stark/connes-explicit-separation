import Connes.GapFormal.HarmonicEntry

/-! costweighted.tex eq:deduct. Sum the sharpened estimate over all spectral tiles. -/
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


variable (k : Link a b Q)
include k

/-- Sum the weighted entry bounds over two spectral bases (eq:deduct). -/
lemma sum_entries (T L R : Op ι) (p : X*T-T*Y = R-L)
    (q : ∀ i j, eig a i = 0 → Block.tile a b L i j = 0)
    (r : ∀ i j, eig b j = 0 → Block.tile a b R i j = 0) :
    Q.avg (fun u => sqF (image a Q u*T-T*image b Q u)) ≤
      rateK*sqF (R-L) + rateG*(Block.fee a Y L + Block.fee b X Rᴴ) +
      rateJ*(sqF (R-L)-sqF R-sqF L) := by
  rw [distance_sum a b Q k,← Block.resolve a b (R-L),← Block.resolve a b R,
    ← Block.resolve a b L,fee_rev]
  have f := Block.weighted a b L (fun i => (eig a i)⁻¹) (eig b)
  have g := Block.weighted a b R (eig a) (fun i => (eig b i)⁻¹)
  rw [act_eig] at f g
  unfold Block.fee Block.pinv
  rw [← f,← g]
  simp only [← sum_sub_distrib,← sum_add_distrib,Finset.mul_sum,tile_sub]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have c := tile_comm a b T i j
  rw [p,tile_sub] at c
  exact entry _ _ _ (eig_nonneg a i) (eig_nonneg b j) (q i j) (r i j) c

include h e d l m z in
/-- Apply the weighted estimate to the matching block and keep the signed interaction
(eq:deduct). -/
theorem same_bound :
    same a b Q E D ≤ rateK*sqF (matchOp H E D) + rateG*burden a b H E D +
      rateJ*interaction H E D := by
  have r : X*(E*D)-(E*D)*Y = matchOp H E D := by
    rw [← Matrix.mul_assoc,m,Matrix.mul_assoc E D Y,z,matchOp]
    simp only [Matrix.mul_assoc]
  have c := match_difference e d h.posSemidef.isHermitian.eq
  have g := sum_entries a b Q k (E*D) _ _ (r.trans c)
    (null_left a b h e l) (null_right a b h d z)
  rw [conjTranspose_conjTranspose] at g
  rw [same,c,burden,interaction]
  simp only [diff] at g ⊢
  linarith only [g]

#print axioms same_bound
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
