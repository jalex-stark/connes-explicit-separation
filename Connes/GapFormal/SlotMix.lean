import Connes.GapFormal.SlotTape

/-! costfirst.tex. Separate all aliases and unused fields before choosing the tests. -/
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

local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)

/-- Unused flag bits and private choices held fixed in the soundness argument (sec:intermediate). -/
abbrev Fixed (F : Type) := (High × High) × Tape F × Tape F
/-- The two active bits and shared prompt data (sec:intermediate). -/
abbrev Situ (F : Type) := Bool × Bool × Geo F
/-- A chosen mode together with a line direction and parameter (sec:intermediate). -/
abbrev Pick (F : Type) := Mode × Bearing F
/-- Independent mode and uniform line data (sec:intermediate). -/
def picks (F : Type) [Field F] [Fintype F] := lot.product (U (Bearing F))

variable (d : Control F)

/-- Rebuild shared data from the active bits and their remaining bits (sec:intermediate). -/
def common (h : High × High) (z : Situ F) : Shared F :=
  ((castBit d h.1 z.1,castBit d h.2 z.2.1),z.2.2)

/-- Reconstruct a full seed from the factored data and two local choices (sec:intermediate). -/
def build (g : Fixed F) (z : Situ F) (x y : Pick F) : Seed F :=
  (common d g.1 z, chosen d g.2.1 x.1 x.2, chosen d g.2.2 y.1 y.2)

/-- Disintegrate the uniform common fields over the flag bits (sec:intermediate). -/
lemma shared_E (f : Shared F → ℝ) :
    (U (Shared F)).E f =
      (U (High × High)).E fun h => (U (Situ F)).E fun z => f (common d h z) := by
  rw [Wire.uniform_prod,Wire.uniform_prod (X:=F) (Y:=F),
    Wire.uniform_prod (X:=High) (Y:=High)]
  simp only [flags d,Wire.uniform_prod (X:=Bool) (Y:=Bool × Geo F),
    Wire.uniform_prod (X:=Bool) (Y:=Geo F)]
  exact Draw.cong _ fun _ => Draw.flip ..

/-- Factor the two independent private fields by the chosen modes (sec:intermediate). -/
lemma both_E (f : Private F × Private F → ℝ) :
    (U (Private F × Private F)).E f =
    (U (Tape F × Tape F)).E fun a => (picks F).E fun x => (picks F).E fun y =>
      f (chosen d a.1 x.1 x.2,chosen d a.2 y.1 y.2) := by
  rw [Wire.uniform_prod,Wire.uniform_prod (X:=Tape F) (Y:=Tape F)]
  have k (v : Private F → ℝ) :
      (U (Private F)).E v = (U (Tape F)).E fun a => (picks F).E fun x =>
        v (chosen d a x.1 x.2) := by simp only [tape d,picks,Draw.product_E]
  simp only [k]
  exact Draw.cong _ fun _ => Draw.flip ..

/-- Disintegrate the full seed law for the pilot average (sec:intermediate). -/
theorem seed_E (f : Seed F → ℝ) :
    (U (Seed F)).E f =
    (U (Fixed F)).E fun g => (U (Situ F)).E fun z =>
      (picks F).E fun x => (picks F).E fun y => f (build d g z x y) := by
  rw [Wire.uniform_prod,shared_E d,
    Wire.uniform_prod (X:=High × High) (Y:=Tape F × Tape F)]
  simp only [both_E d]
  exact Draw.cong _ fun _ => Draw.flip ..

#print axioms shared_E
#print axioms seed_E
end MIPStar.GapFormal.ScalePrice.First.Slot
