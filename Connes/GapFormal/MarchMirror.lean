import Connes.GapFormal.MarchTransfer

/-! costshift.tex. Removing the orthogonal mirror stack. -/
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

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} (v : ι → ℂ)
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [DecidableEq S] in
/-- Sum out a commuting family of mirror projectors in a comparison (sec:freegame). -/
lemma risk_sum {R : Projectors S ι} (h : Apart M R) (g : Apart N R)
    (f : A → B → Bool) : ∑ s, risk M N (R.E s *ᵥ v) f = risk M N v f := by
  simp only [risk]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [commute_vec v (g b _),commute_vec (N.E b *ᵥ v) (h a _),
    sum_ite_irrel,total,sum_const_zero]

section
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] {J M : Projectors (Q × V) ι} {X : Projectors V ι} (v : ι → ℂ)
    (z : Q × V)

/-- Sum auxiliary charges over the mirror outcomes and retain the physical events (sec:freegame). -/
lemma aux_drop (h : Apart J M) (g : Apart X M) :
    ∑ z, aux K J X (M.E z *ᵥ v) z ≤
    ∑ i, risk X (group J (K.test i)) v (K.bad i) := by
  unfold aux
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← risk_sum v g (h.coarseL (K.test i))]
  refine sum_le_sum fun a _ => ?_
  exact single_le_sum (f:=fun t =>
    ∑ u, if K.bad i u t then N₂ (X.E u *ᵥ coarse J (K.test i) t *ᵥ M.E a *ᵥ v)
      else 0)
    (fun _ _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl)
    (mem_univ (K.test i a))

omit [DecidableEq V] in
/-- Resolve the energy over the orthogonal mirror branches (sec:freegame). -/
lemma energy_sum (h : Apart J M) (g : Apart X M) :
    ∑ z, energy K J X (M.E z *ᵥ v) = energy K J X v := by
  unfold energy
  rw [← Draw.sum]
  refine Draw.cong _ fun k => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have hq (z : Z) : Commute (branch J q) (M.E z) := h.coarseL Prod.fst q z
  have hs (z : Z) : Commute (signed K J q k) (M.E z) := h.mult _ z
  have hw (z : Z) : Commute (walk K X q k) (M.E z) :=
    g.mult (fun u => sign K q u k) z
  simp only [cost,commute_vec v (hq _),commute_vec v (hs _),
    commute_vec (branch J q *ᵥ v) (hw _),← mulVec_sub,total]

end
#print axioms aux_drop
#print axioms energy_sum
end MIPStar.GapFormal.ScalePrice.Travel
