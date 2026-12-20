import Connes.GapFormal.DecodeMiss

/-! costrank.tex. A wrong report can still agree on a small set of parameters. -/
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


/-- Probability of a line report different from the label's restriction (sec:directions). -/
def failure (w : Line F) := 1-(ρ w).w (Codes.answer (some g) w)
/-- Mean line failure probability (sec:directions). -/
def tau := (Lns).E (failure ρ g)
/-- Point probability of missing the given label (sec:directions). -/
def zeta (x : Point F) := 1-(pointLaw ρ x).w (g.val x)

omit [Fintype F] in
/-- Reading the label's line answer gives its value on the line (sec:directions). -/
lemma reads (w : Line F) (t : F) : readAt t (Codes.answer (some g) w) = g.val (run w t) :=
  Codes.predicts (some g) w t

/-- Line failure is nonnegative (sec:directions). -/
lemma fail_nn (w : Line F) : 0 ≤ failure ρ g w := sub_nonneg.mpr (weight_max _ _)
/-- Line failure is at most one (sec:directions). -/
lemma fail_cap (w : Line F) : failure ρ g w ≤ 1 := sub_le_self _ ((ρ w).pos _)
/-- Mean line failure is nonnegative (sec:directions). -/
lemma tau_nn : 0 ≤ tau ρ g := (Lns).nn (fail_nn ρ g)
/-- Mean line failure is at most one (sec:directions). -/
lemma tau_cap : tau ρ g ≤ 1 := ((Lns).mono (fail_cap ρ g)).trans ((Lns).const _).le
/-- Point failure is nonnegative (sec:directions). -/
lemma zeta_nn (x : Point F) : 0 ≤ zeta ρ g x := sub_nonneg.mpr (weight_max _ _)

/-- Point failure is at most the incident average of line failures (sec:directions). -/
lemma zeta_le (x : Point F) : zeta ρ g x ≤ across (failure ρ g) x := by
  unfold zeta across failure
  rw [Draw.sub,Draw.const]
  apply sub_le_sub_left
  change _ ≤ (Par).E (fun s => (nearby ρ x s).w (g.val x))
  refine (Par).mono fun s => ?_
  have e := atom_le (ρ (name x s)) (readAt (x 0)) (Codes.answer (some g) (name x s))
  rw [reads,line_point] at e
  exact e

/-- Point agreement is at least one minus mean line failure (sec:directions). -/
lemma hit_tau : 1-tau ρ g ≤ hit ρ g.val := by
  have k := (Pts).mono (zeta_le ρ g)
  rw [across_mean] at k
  unfold zeta at k
  rw [Draw.sub,Draw.const] at k
  unfold tau hit
  linarith only [k]

#print axioms zeta_le
#print axioms hit_tau
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
