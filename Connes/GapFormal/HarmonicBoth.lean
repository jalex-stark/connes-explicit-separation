import Connes.GapFormal.HarmonicCorner

/-! costblock.tex. The centered directional difference on the missed block. -/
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


include e in
/-- Control both off-support sides of a Hermitian matrix retaining the corner (sec:flow). -/
lemma double_side (s : Xᴴ = X) :
    2*sqF (X*(1-E)) ≤ sqF X + sqF ((1-E)*X*(1-E)) := by
  have g := split_l e (X*(1-E))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at g
  have v := proj_right (orth_complement e) (E*X)
  rw [← adj (E*X),conjTranspose_mul,e.star,s] at v
  linarith only [g,v,split_r e X]

include e in
/-- Apply the two-sided bound relative to a supported comparison matrix (sec:flow). -/
lemma shifted (s : Xᴴ = X) (t : Yᴴ = Y) (u : X*E = X) :
    2*sqF (Y*(1-E)) ≤ sqF (X-Y) + sqF ((1-E)*Y*(1-E)) := by
  have g := double_side e (X:=X-Y) (by rw [conjTranspose_sub,s,t])
  have r : X*(1-E) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,u,sub_self]
  rw [Matrix.mul_assoc (1-E),Matrix.sub_mul,r,zero_sub,Block.neg_sq,Matrix.mul_neg,Block.neg_sq,
    ← Matrix.mul_assoc] at g
  exact g

/-- Control each missed label mean by its variation and missed corner (sec:flow). -/
lemma shifted_at (j : A) (i : F) (u : ℝ) :
    2*sqF (kept Q h p T u i*(1-(T j).E i)) ≤
      sqF (slice Q h (T j) i u - kept Q h p T u i) +
      p.E fun l => sqF ((1-(T j).E i)*slice Q h (T l) i u*(1-(T j).E i)) := by
  have v : slice Q h (T j) i u * (T j).E i = slice Q h (T j) i u := by
    rw [slice_eq,Matrix.mul_assoc,(T j).proj]
  refine (shifted (orth (T j) i) (slice_pos Q h (T j) i u).posSemidef.isHermitian.eq
    (kept_nn Q h p T u i).posSemidef.isHermitian.eq v).trans (add_le_add le_rfl ?_)
  rw [kept,← m_left,← m_right]
  exact sub_nonneg.mp (mpos p _)

#print axioms shifted_at
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
