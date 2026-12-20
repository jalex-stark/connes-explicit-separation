import Connes.GapFormal.MarchRecover

/-! costshift.tex and costpacked.tex, sec:packed. Comparing the old answers on a data branch. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)

variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)
local notation "Z" => Q × V
variable {C : Type} [Fintype C] [DecidableEq C] (report : V → I → C)

/-- Measurement of an old answer, translated in the question fiber (sec:packed). -/
def restore (q : Q) (k : V) :=
  group (reflect X (fun u => T.scheme.mark q u k) J) T.old

/-- Recover a summary by conjugating the old answer measurement at a seed (sec:packed). -/
def recovered (s k : V) := group (restore T J X (T.ask s) k) (report s)
/-- Read a summary from the opposite data measurement (sec:packed). -/
def known (s : V) := group D (fun b => report s (T.answer b))
/-- Project the input onto the specified seed outcome (sec:packed). -/
def dataVector (s : V) := coarse D T.seed s *ᵥ v
/-- Record the seed together with its reported summary (sec:packed). -/
def ticket (b : B) := (T.seed b,report (T.seed b) (T.answer b))

omit [Fintype Q] [DecidableEq Q] [DecidableEq V] in
/-- The recovered and known summary measurements commute (sec:packed). -/
lemma restore_apart {J : Projectors A ι} {X : Projectors V ι} {D : Projectors B ι}
    (h : Apart J D) (g : Apart X D) (s k : V) :
    Apart (recovered T J X report s k) (known T D report s) :=
  (((h.reflectL _ g).coarseL _).coarsen _ _)

omit [Fintype Q] [DecidableEq Q] in
/-- Charge a summary mismatch to disagreement of the underlying answers (sec:packed). -/
lemma restore_charge {J : Projectors A ι} {X : Projectors V ι} {D : Projectors B ι}
    (h : Apart J D) (g : Apart X D) (s k : V) :
    risk (recovered T J X report s k) (known T D report s)
      (dataVector T D v s) mismatch ≤
    risk (reflect X (fun u => T.scheme.mark (T.ask s) u k) J) D (dataVector T D v s)
      (fun a b => mismatch (T.old a) (T.answer b)) := by
  rw [recovered,restore,regroup,known,readout _ (h.reflectL _ g)]
  refine risk_mono _ _ _ ?_
  intro a b
  simp only [mismatch,decide_eq_true_eq]
  exact fun e r => e (congrArg (report s) r)

omit [Fintype Q] [Fintype I] [DecidableEq Q] in
/-- Sum the recovered comparisons over all seeds using the signed penalty (sec:packed). -/
lemma restore_total (k : V) :
    ∑ s, risk (reflect X (fun u => T.scheme.mark (T.ask s) u k) J) D
      (dataVector T D v s) (fun a b => mismatch (T.old a) (T.answer b)) =
    ∑ b, penalty T J X D v b k := by
  unfold risk
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (T.seed b)]
  · simp only [dataVector,mulVec_mulVec _ (D.E b),mul_part,turn_sq]
    rfl
  · intro s _ e
    simp only [dataVector,mulVec_mulVec _ (D.E b),mul_part,if_neg (Ne.symm e),
      zero_mulVec,mulVec_zero,zero,ite_self,sum_const_zero]
  simp

#print axioms restore_charge
#print axioms restore_total
end MIPStar.GapFormal.ScalePrice.Travel
