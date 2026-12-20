import Connes.GapFormal.DecodeMissMean

/-! costrank.tex. Compare the most probable symbol to a nearby label. -/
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
variable (g : Codes.Label F)


/-- Compare squared mass to the probability of a named symbol and the mode (sec:directions). -/
lemma compare_symbol [Nontrivial A] (p : Draw A) (j : A) (t a : ℝ) (h : 1-p.w j ≤ a) :
    mass p.w ≤ 1-t + (2*t-1)*miss (champion p.w) j + |a-t| + (a-(1-p.w j)) := by
  refine (below_top p).trans ?_
  unfold top miss
  by_cases e : champion p.w = j
  · rw [if_pos e,e]
    linarith only [neg_le_abs (a-t)]
  rw [if_neg e]
  linarith only [outside p e,h,le_abs_self (a-t)]

/-- Apply the symbol inequality to a label near the point modes (sec:directions). -/
lemma compared [CharP F 2] (q : Fintype.card F = 2^18) :
    1-loss ρ ≤ 1-tau ρ g + (2*tau ρ g-1)*apart (Pts) (mode ρ) g.val +
      radius + Grove.h := by
  have k := (Pts).mono fun x => compare_symbol (pointLaw ρ x) (g.val x)
    (tau ρ g) _ (zeta_le ρ g x)
  change (Pts).E (fun x => mass (pointLaw ρ x).w) ≤
    (Pts).E (fun x => 1-tau ρ g + (2*tau ρ g-1)*miss (mode ρ x) (g.val x) +
      |across (failure ρ g) x-tau ρ g|+(across (failure ρ g) x-zeta ρ g x)) at k
  rw [Draw.add,Draw.add,Draw.add,Draw.const,Draw.scale,Draw.sub,across_mean] at k
  have i : (Lns).E (failure ρ g) = tau ρ g := rfl
  rw [i] at k
  unfold loss apart
  linarith only [k,fail_deviation ρ g q,zeta_lower ρ g q,
    mul_le_of_le_one_right Grove.h_pos.le (tau_cap ρ g)]

#print axioms compared
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
