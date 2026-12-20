import Connes.GapFormal.HarmonicLocal

/-! costblock.tex eq:blockloss, convexity of the preserved term. -/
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

variable (P R : Projectors F ι)

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))


/-- The preserved correlation is convex under averaging Hermitian inputs (eq:blockloss). -/
lemma preserved_mix (p : Draw A) (T : A → Op ι) (g : ∀ i, (T i)ᴴ = T i) :
    tr (mix p.w T * L S (mix p.w T)) ≤ p.E (fun i => tr (T i * L S (T i))) := by
  simp only [L_pair]
  rw [Draw.flip p]
  refine (Pts).mono fun x => ?_
  rw [Draw.sum]
  refine sum_le_sum fun j _ => ?_
  let M := (S.M x).E j
  have a := mean_pos S x j
  have e := sub_nonneg.mp (mpos p (fun i => sandwich a (T i)))
  have w : mix p.w (fun i => sandwich a (T i)) = sandwich a (mix p.w T) := by
    simp only [sandwich,m_left,m_right]
  rw [w,sand_sq a (m_herm p T g)] at e
  have v (Z : Op ι) : tr (M*Z*M*Z) = tr (Z*M*Z*M) := by
    rw [cycle]; simp only [Matrix.mul_assoc]
  change tr (M*_*M*_) ≤ _ at e
  simp only [sand_sq a (g _)] at e
  simpa only [M,show ∀ Z, tr ((S.M x).E j*Z*(S.M x).E j*Z) =
    tr (Z*(S.M x).E j*Z*(S.M x).E j) from v] using e

/-- Control average loss by variance plus the loss of the mean (eq:blockloss). -/
lemma loss_mix (p : Draw A) (T : A → Op ι) (g : ∀ i, (T i)ᴴ = T i) :
    p.E (fun i => loss S (T i)) ≤ varM p T + loss S (mix p.w T) := by
  simp only [loss,Draw.sub,varM]
  linarith only [preserved_mix S p T g]

/-- The full loss is an average of the conditional mismatch costs (eq:blockloss). -/
lemma loss_eq {U : Op ι} (s : Uᴴ = U) :
    loss S U = (Pts).E (fun x => localCost (S.lines x) (S.P x) U) := by
  simp only [loss,L_pair,local_trace _ _ s,Draw.sub,Draw.const,Scan.M]

#print axioms loss_mix
#print axioms loss_eq
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
