import Connes.GapFormal.MarchSigned

/-! costshift.tex. Summing the root penalty over seeds and private tapes. -/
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
variable (M : Projectors (Q × V) ι) (R : Fin 3 → Projectors (Q × V) ι)

/-- Root cost of the data, mirror and reference comparisons (sec:freegame). -/
def bill := (1+√2)*√(copy T J D v) + price T.scheme (group J T.label) X M R v

omit [Fintype I] in
/-- Sum the conditional penalties over the data measurement (sec:freegame). -/
lemma penalty_sum (k : V) :
    ∑ b, penalty T J X D v b k ≤
    (√(∑ b, N₂ (target T J X D v b k)) + √(copy T J D v))^2 :=
  (sqrt_le_iff.mp (Signal.sum_triangle (fun b => sq_nonnegative (target T J X D v b k))
    (partial_nn T J D v) (fun b => penalty_le T J X D v b k))).2

variable {J X D M R}

omit [Fintype I] in
/-- Bound the mean root penalty of the recovered measurement (sec:freegame). -/
theorem recover (h : Apart J D) (g : Apart X D) (hm : Apart J M) (gm : Apart X M)
    (hr : ∀ i, Apart J (R i)) (gr : ∀ i, Apart X (R i)) :
    √((U V).E (fun k => ∑ b, penalty T J X D v b k)) ≤ bill T J X D v M R := by
  have e := (U V).triangle
    (fun k => sum_nonneg (s:=univ) fun b _ => sq_nonnegative (target T J X D v b k))
    (fun _ => risk_nn v J D (compare T)) (penalty_sum T J X D v)
  rw [Draw.const] at e
  have a := selected_data T v h g
  have b := joint T.scheme v R (hm.coarseL T.label) gm
    (fun i => (hr i).coarseL T.label) gr
  refine (e.trans (add_le_add (a.trans (add_le_add le_rfl b)) le_rfl)).trans ?_
  unfold bill copy
  exact le_of_eq (by ring)

#print axioms recover
end MIPStar.GapFormal.ScalePrice.Travel
