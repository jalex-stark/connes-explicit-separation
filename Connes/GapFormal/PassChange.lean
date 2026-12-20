import Connes.GapFormal.PassUnpack

/-! costshift.tex. Changing the shared state under the loss projection. -/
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

/-- Mean squared cost of replacing translated branches by one vector per seed (sec:freegame). -/
def fare (w : V → V → ι × κ → ℂ) (a : V → ι × κ → ℂ) :=
  (U V).E fun s => ∑ r, N₂ (a s - w r s)

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Changing the state increases root rejection by at most its distance (sec:freegame). -/
lemma difference (z a : ι × κ → ℂ) (s k l : V) :
    result T S f g J L X Y z s k l ≤
    (√(result T S f g J L X Y a s k l)+√(N₂ (a-z)))^2 := by
  apply (sqrt_le_iff.mp _).2
  rw [← chord,chord_symm]
  exact BridgeJoin.event_shift _ _ _ _ _

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Transfer the averaged comparison to a new array of states (sec:freegame). -/
lemma change (w : V → V → ι × κ → ℂ) (a : V → ι × κ → ℂ) :
    √(run T S f g J L X Y w) ≤
    √(run T S f g J L X Y (fun _ => a)) + √(fare w a) := by
  have u : (U (K₀)).E (fun t => ∑ r, N₂ (a t.2.2 - w r t.2.2)) = fare w a := by
    simp only [Wire.uniform_prod,Draw.const,fare]
  rw [← u]
  refine Draw.triangle _ (fun _ => sum_nonneg fun _ _ => event_nn _ _ _ _)
    (fun _ => sum_nonneg fun _ _ => sq_nonnegative _) fun t => ?_
  exact (sqrt_le_iff.mp (Signal.sum_triangle
    (fun r => show 0 ≤ evaluate T S f g J L X Y (fun _ => a) t r from event_nn _ _ _ _)
    (fun r => sq_nonnegative (a t.2.2 - w r t.2.2))
    (fun r => difference T S f g J L X Y (w r t.2.2) (a t.2.2) _ _ _))).2

#print axioms change
end MIPStar.GapFormal.ScalePrice.Passage
