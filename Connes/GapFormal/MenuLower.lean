import Connes.GapFormal.MenuBank

/-! sec:packed. From the prompt identity to the independent free letter gap. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tableau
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
open Passage
open Incidence (Pairing Design Label)
open Panel (Face word)

variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι × κ → ℂ) (M : AKey → Projectors A ι) (N : BKey → Projectors B κ)
variable (d : Fiber P.twist T.ask T.scheme) (e : Fiber P.twist S.ask S.scheme)
    {δ : ℝ} (X : Alice → Projectors A ι) (Y : Bob → Projectors B κ)

include d e in
/-- Lower bound the normalized weighted loss for fixed aliases (sec:packed). -/
lemma fixed_lower (h : Prior T.ask S.ask T.report S.report δ) :
    δ/4900*N₂ v ≤ ordered (fee T S G P v M N) / (1024*256) := by
  rw [collect]
  have a : δ/4900*N₂ v ≤ due T S G P v M N / 65536 :=
    Panel.raw T S (board M N) v (M .ask) (N .ask) (N .mirror) (M .mirror)
      (fun i => N (.ref i)) (fun i => M (.ref i)) G P d e h
  linarith only [a]

/-- Rejection event for the actual pair of questions (sec:packed). -/
def actual (x : Alice) (y : Bob) :=
  event v (X x) (Y y) (bad T S G P x.1 y.1)

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Compute the free game loss as a uniform mean of the rejection events (sec:packed). -/
lemma bookkeeping :
    GapFormal.loss (game T S G P) X Y v =
    (∑ x, ∑ y, actual T S G P v X Y x y) / (1024*256) := by
  simp only [GapFormal.loss,avg,Game.μ,total,actual,
    show ∀ x y, (game T S G P).w x y = 1 from fun _ _ => rfl,
    show ∀ x y, BridgeJoin.reject (game T S G P) x y = bad T S G P x.1 y.1 from
      fun x y => funext fun a => funext (reject_eq T S G P x y a),
    ← mul_sum,div_eq_inv_mul,mul_one]

include d e in
/-- Extend the lower bound to arbitrary dependence on the visible aliases (sec:packed). -/
lemma general (h : Prior T.ask S.ask T.report S.report δ) :
    δ/4900*N₂ v ≤ GapFormal.loss (game T S G P) X Y v := by
  rw [bookkeeping]
  obtain ⟨i,j,a⟩ := select_pair countA countB positiveA positiveB (actual T S G P v X Y)
  refine (fixed_lower T S G P v (fun x => X ⟨x,i x⟩) (fun y => Y ⟨y,j y⟩) d e h).trans ?_
  exact div_le_div_of_nonneg_right a (by norm_num)

variable [Nonempty A] [Nonempty B]

include d e in
/-- The free game's finite-dimensional gap is at least the old gap divided by 4900 (sec:packed). -/
theorem finite (h : Prior T.ask S.ask T.report S.report δ) (b : δ ≤ 1) :
    (game T S G P).qValue ≤ 1-δ/4900 :=
  First.Slot.pvm_bound _ (by rw [total]; norm_num) (by linarith only [b])
    (fun w X Y => general T S G P w d e X Y h)

#print axioms bookkeeping
#print axioms finite
end MIPStar.GapFormal.ScalePrice.Tableau
