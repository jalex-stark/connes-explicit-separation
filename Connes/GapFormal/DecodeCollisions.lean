import Connes.GapFormal.DecodeMoments

/-! costrank.tex. Between-report collisions and within-line variation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable (ρ : Reports F)


/-- Bound average collision excess using degree and raw collision loss (sec:directions). -/
lemma d_bound (q : Fintype.card F = 2^18) :
    (1-Grove.h)*(Lns).E (D ρ) ≤ Grove.h*rawLoss ρ := by
  have k (w : Line F) : (1-Grove.h)*D ρ w ≤
      Grove.h*(1-(Par).E (fun t => mass (P ρ w t))) := by
    have e : (Par).E (fun t => mass (P ρ w t))-mass (ρ w).w ≤
        Grove.h*(1-mass (ρ w).w) := by
      simp only [P_mass]
      exact random_excess (ρ w) (Par) readAt (small_collision q)
    rw [D_eq]
    linarith only [e]
  have i := (Lns).mono k
  rw [Draw.scale,Draw.scale,Draw.sub,Draw.const] at i
  rw [raw_moment]
  exact i

/-- Control the within-line rank variance by average collision excess (sec:directions). -/
lemma internal_le : internalVar (P ρ) ≤ (Lns).E (D ρ) := by
  refine (Lns).mono fun w => ?_
  rw [D_eq]
  exact sub_le_sub_left (random_sorted (ρ w) (Par) readAt) _

/-- Squared distance is symmetric (sec:directions). -/
lemma reverse_dist (f g : A → ℝ) : dist f g = dist g f := by
  rw [dist_eq,dist_eq,inner_flip,add_comm (mass f)]

/-- Sorting contracts the incident distance to at most the directional change (sec:directions). -/
lemma dist_le : jointDist (U ρ) (P ρ) ≤ change ρ := by
  have i := incident (fun x w => dist (pointLaw ρ x).w (localLaw ρ w (x 0)).w)
  simp only [param] at i
  unfold change price nearby
  simp only [reverse_dist (pointLaw ρ _).w] at i
  rw [i]
  refine (Lns).mono fun w => (Par).mono fun t => ?_
  refine le_trans (down_contract (left (Word F) (pointLaw ρ (run w t)).w)
    (left (Word F) (localLaw ρ w t).w)) ?_
  rw [left_dist,reverse_dist]

#print axioms d_bound
#print axioms internal_le
#print axioms dist_le
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
