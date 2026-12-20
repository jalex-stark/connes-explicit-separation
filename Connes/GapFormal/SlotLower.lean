import Connes.GapFormal.SlotBits

/-! costfirst.tex. A lower bound on loss for every projective strategy on the raw prompts. -/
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
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)
variable (u : ι × κ → ℂ) (M : Raw F ι) (N : Raw F κ)

variable (i : Side) (g : Fixed F) (z : Situ F) (m n : Mode) (x y : Bearing F)
local notation "any" => (fun _ => true)

open BridgeHybrid
variable (t o : Bool) (p : First.Pair F) (w : First.Weight F)
local notation "A₀" => (staff d i (Prod.fst g) (Prod.fst (Prod.snd g)) M)
local notation "B₀" => (staff d (!i) (Prod.fst g) (Prod.snd (Prod.snd g)) N)

open Decoder (reverse)
local notation "L₀" => (staff d false (Prod.fst g) (Prod.fst (Prod.snd g)) M)
local notation "R₀" => (staff d true (Prod.fst g) (Prod.snd (Prod.snd g)) N)
local notation "ζ" => (trial r e c d u M N false g t o p w)

/-- Regroup type, address, weight and packet coordinates (sec:intermediate). -/
def reorder :
    (First.Pair F × First.Weight F) × Bool × Bool × Packet F ≃ Situ F where
  toFun v := (v.2.1,v.2.2.1,v.1.1,v.1.2,v.2.2.2)
  invFun v := ((v.2.2.1,v.2.2.2.1),v.1,v.2.1,v.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Compute the uniform shared data mean in the regrouped order (sec:intermediate). -/
lemma average (f : Situ F → ℝ) :
    (U (Situ F)).E f =
    ((Pairs).product (Wts)).E (fun a => (Coin).E fun t => (Coin).E fun o =>
      (Pk).E fun z => f (t,o,a.1,a.2,z)) := by
  rw [← Wire.uniform_equiv reorder f,Wire.uniform_prod,Draw.product_E,
    Wire.uniform_prod (X:=First.Pair F) (Y:=First.Weight F)]
  simp only [Wire.uniform_prod (X:=Bool) (Y:=Bool × Packet F),
    Wire.uniform_prod (X:=Bool) (Y:=Packet F)]
  rfl

/-- Bound the ideal cost by the selected comparisons averaged over shared data
(sec:intermediate). -/
theorem joint :
    ideal u L₀ R₀ r e c = (U (Situ F)).E (fun z =>
      six (test r e c d u M N false g z)) := by
  rw [average,ideal]
  refine Draw.cong _ fun a => ?_
  rw [← balance r e c d u M N g a.1 a.2]
  refine Draw.cong _ fun b => Draw.cong _ fun z => ?_
  rw [six_E]
  rfl

/-- Every projective strategy on the visible prompts loses at least one part in 14500
(sec:intermediate). -/
theorem lower (q : Fintype.card F = 2^18) :
    1/14500*N₂ u ≤ GapFormal.loss (game r e c d) M N u := by
  apply remove r e c d u M N q
  rw [seed_E,← Draw.scale]
  conv_lhs => rw [← (U (Fixed F)).const (999/1000*N₂ u)]
  apply Draw.mono
  intro b
  have h := Arc.ideal_gap u (staff d false b.1 b.2.1 M)
    (staff d true b.1 b.2.2 N) r e c q
  rw [joint r e c d u M N b] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Draw.mono _ (fun z => paid_modes r e c d u M N b z)) (by norm_num))

#print axioms joint
#print axioms lower
end MIPStar.GapFormal.ScalePrice.First.Slot
