import Connes.GapFormal.HarmonicIncidence

/-! costblock.tex. From a common retained part to the diagonal terms. -/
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

open Real
variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)


include a in
/-- Preserved correlation increases with the positive input (sec:flow). -/
lemma retained (w : X ≤ Y) {M : Op ι} (m : Mᴴ = M) :
    tr (X*M*X*M) ≤ tr (Y*M*Y*M) := by
  have u := bound_left w (self_nn a m)
  have v := bound_right (sandwich_le w m) (a.trans w)
  simp only [Matrix.mul_assoc] at u v ⊢
  exact u.trans v

include a in
/-- Lower bound the retained correlation by mass less twice the missed cost (sec:flow). -/
lemma retained_lb {M : Op ι} (m : Mᴴ = M) :
    sqF X - 2*tr ((1-M)*X^2) ≤ tr (X*M*X*M) := by
  have p := sqF_nn (sandwich a (1-M))
  rw [sand_sq a (by rw [conjTranspose_sub,conjTranspose_one,m])] at p
  rw [sq_trace a,pow_two]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,tr_sub] at p ⊢
  rw [cycle X M X,rotate _ M] at p
  simp only [Matrix.mul_assoc] at p ⊢
  linarith only [p]

/-- Cost of missing the proposed retained effects (sec:flow). -/
def missed (Z : F → Op ι) := ∑ i, tr ((1-(M₀).E i)*(Z i)^2)

include a in
/-- Bound mismatch by the unretained squared mass and both missed contributions (sec:flow). -/
lemma mismatch_lb (Z : F → Op ι) (hz : ∀ i, 0 ≤ Z i) (gz : ∀ i, Z i ≤ X) :
    localCost p T X ≤ sqF X - (∑ i, sqF (Z i)) + 2*missed p T Z := by
  rw [local_trace p T a.posSemidef.isHermitian.eq,missed]
  have r := sum_le_sum (s:=univ) fun i _ =>
    (retained_lb (hz i) ((M₀).posSemidef i).isHermitian.eq).trans
      (retained (hz i) (gz i) ((M₀).posSemidef i).isHermitian.eq)
  rw [sum_sub_distrib,← Finset.mul_sum] at r
  linarith only [r]

#print axioms mismatch_lb
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
