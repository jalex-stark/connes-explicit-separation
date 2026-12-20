import Connes.GapFormal.PassMerged

/-! sec:packed. The two end comparisons with data. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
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
open Travel

variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (P : Projectors A ι) (D : Projectors B ι) (v : ι → ℂ)
variable (J : Projectors A ι) (L : Projectors B ι) (X Y : Projectors V ι)

/-- Sum the recovery penalties over all data outcomes (sec:packed). -/
def charge (k : V) := ∑ b, penalty T J X D v b k
/-- Recovered measurement at a fixed tape and seed (sec:packed). -/
def shift (k s : V) := recovered T J X f s k

omit [Fintype Q] [Fintype I] [DecidableEq Q] [DecidableEq V] in
/-- The recovery penalty sum is nonnegative (sec:packed). -/
lemma charge_nn (k : V) : 0 ≤ charge T D v J X k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

variable {P D J L X Y}
omit [Fintype Q] [DecidableEq Q] in
/-- Compare a recovered endpoint with its known data array (sec:packed). -/
lemma endpoint (h : Apart J D) (d : Apart X D) (k : V) :
    length (see (shift T f J X k) (dataVector T D v)) (certified T D v f) ≤
      √2*√(charge T D v J X k) := by
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact sqrt_le_sqrt (measured T v f h d k)

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- The two shifted measurements commute across the players (sec:packed). -/
lemma shifted_apart (e : Apart J L) (h : Apart J Y) (p : Apart X L)
    (q : Apart X Y) (k l s : V) :
    Apart (shift T f J X k s) (shift S g L Y l s) := by
  have d := e.reflectL (fun u => T.scheme.mark (T.ask s) u k) p
  have r := h.reflectL (fun u => T.scheme.mark (T.ask s) u k) q
  have b := (d.symm.reflectL (fun u => S.scheme.mark (S.ask s) u l) r.symm).symm
  exact (b.coarsen T.old S.old).coarsen (f s) (g s)

#print axioms endpoint
#print axioms shifted_apart
end MIPStar.GapFormal.ScalePrice.Passage
