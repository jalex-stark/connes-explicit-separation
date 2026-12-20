import Connes.GapFormal.PassBranch

/-! costshift.tex. Normalization of the branch change. -/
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
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (J : Projectors A ι) (L : Projectors B κ) (X : Projectors V ι) (Y : Projectors V κ)
    (p : Twist V) (d : Fiber p T.ask T.scheme) (e : Fiber p S.ask S.scheme)
    (v : ι × κ → ℂ)
variable (D : Projectors B κ) {δ : ℝ}
local notation "K₀" => V × V × V

omit [Fintype Q] [Fintype I] [Fintype A] [DecidableEq Q] [DecidableEq I] in
/-- Summing the original branch energies recovers the squared norm (sec:freegame). -/
lemma basis_total : ∑ r, N₂ (basis T v D r) = N₂ v := by
  have a := total ((right ι).pvm (group D T.seed)) v
  exact a

include d e in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Sum the old gap lower bounds over the moved branches (sec:freegame). -/
lemma branch_lower (h : Prior T.ask S.ask f g δ) :
    δ*N₂ v ≤ run T S f g J L X Y (shiftedBranch T X Y p v D) := by
  rw [← basis_total T v D,mul_sum,run,Draw.sum]
  exact sum_le_sum fun r _ =>
    private_gap T S f g J L X Y p d e (basis T v D r) h r

omit [DecidableEq V] in
/-- A uniform sum of a repeated term recovers the counting sum (sec:freegame). -/
lemma count (x : V → ℝ) : (U V).E (fun s => ∑ _ : V, x s) = ∑ s, x s := by
  simp only [Draw.E,Draw.uniform,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α:=V) :
    (Fintype.card V:ℝ) ≠ 0),one_mul]

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Remove an unused branch index against the uniform seed normalization (sec:freegame). -/
lemma unroll (w : V → ι × κ → ℂ) :
    run T S f g J L X Y (fun _ => w) = (U V).E (fun k => (U V).E (fun l =>
      ∑ s, result T S f g J L X Y (w s) s k l)) := by
  simp only [run,evaluate,Wire.uniform_prod,count]

#print axioms basis_total
#print axioms branch_lower
#print axioms unroll
end MIPStar.GapFormal.ScalePrice.Passage
