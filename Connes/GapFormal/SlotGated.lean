import Connes.GapFormal.SlotMix

/-! costfirst.tex. Rank gating costs only the probability of the deleted comparisons. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

open Connes.Dinur Connes.Dinur.Bridge
open BridgeJoin (event event_nn event_le reject sq_nonnegative)
local notation "N₂" => BridgeJoin.sq
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)

/-- Projective measurements indexed by visible questions (sec:intermediate). -/
abbrev Raw (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] :=
  Prompt F → Projectors (Answer F) ι
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)
variable (u : ι × κ → ℂ) (M : Raw F ι) (N : Raw F κ)

/-- Disagreement of a specified pair of summaries under the visible measurements
(sec:intermediate). -/
def risk (s : Seed F) (t : Test F) :=
  err u (M (ask d false s)) (N (ask d true s)) (fun _ => true) (fun _ => true) t.1 t.2

/-- Unrestricted comparison cost before rank checks (sec:intermediate). -/
def idealLoss (s : Seed F) := risk d u M N s (idealTest r e c d s)
/-- Physical comparison cost after rank checks (sec:intermediate). -/
def realLoss (s : Seed F) := risk d u M N s (actual r e c d s)

/-- The game loss is the expected physical comparison cost (sec:intermediate). -/
theorem loss_eq :
    GapFormal.loss (game r e c d) M N u = (U (Seed F)).E (realLoss r e c d u M N) := by
  rw [GapFormal.loss,draw]
  refine Draw.cong _ fun s => ?_
  rw [realLoss,risk,plain]
  congr 1
  funext a b
  simp only [reject,game,cell,visible_at]
  by_cases k : (actual r e c d s).1 a = (actual r e c d s).2 b <;> simp [k]

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- A pair with independent projected directions passes every relevant rank check
(sec:intermediate). -/
lemma eligible {x y : V F} (h : independent x y) (m n : Mode) : includePair x y m n := by
  have v : regular y := fun k => h.2 ⟨0,k.trans (zero_smul _ _).symm⟩
  cases m <;> cases n <;> first | exact h | exact h.1 | exact v | trivial

/-- The omitted comparisons cost at most the mass of the rank exceptions (sec:intermediate). -/
lemma gated (s : Seed F) : idealLoss r e c d u M N s ≤ realLoss r e c d u M N s+
    Stage.tag (¬independent (raw s.2.1) (raw s.2.2))*N₂ u := by
  by_cases k : independent (raw s.2.1) (raw s.2.2)
  · have i : keep d s := eligible k _ _
    simp only [idealLoss,realLoss,actual,if_pos i,Stage.tag,not_true_eq_false,k,
      ite_false,zero_mul,add_zero,le_refl]
  rw [Stage.tag,if_pos k,one_mul]
  exact le_add_of_nonneg_of_le (err_nn ..) (event_le ..)

#print axioms loss_eq
#print axioms gated
end MIPStar.GapFormal.ScalePrice.First.Slot
