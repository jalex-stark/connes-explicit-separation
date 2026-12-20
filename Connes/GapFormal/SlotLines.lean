import Connes.GapFormal.SlotStaff

/-! costfirst.tex. The shared point and two independent line parameters in P. -/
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

/-- Average the ordered pilot comparison over transcript packets (sec:intermediate). -/
def trial (m n : Mode) := (Pk).E fun a => test r e c d u M N i g (t,o,p,w,a) m n

/-- Two line modes realize the raw point disagreement (sec:intermediate). -/
theorem LL :
    trial r e c d u M N i g t o p w .line .line = lines u A₀ B₀ p t := by
  rw [trial,Wire.uniform_prod]
  unfold lines Wide.clash
  refine Draw.cong _ fun z => ?_
  have l (k : Report F) :
      test r e c d u M N i g (t,o,p,w,z,k) .line .line =
      (Dirs).E (fun x => (Dirs).E fun y =>
        event u ((A₀).line t (key t p) (through z x)) ((B₀).line t (key t p) (through z y))
          (fun a b => decide (readAt x.2 a ≠ readAt y.2 b))) := by
    refine Draw.cong _ fun x => Draw.cong _ fun y => ?_
    rw [fee,line_display,line_display]
    exact lone u _ _ (readAt x.2) (readAt y.2)
  simp only [l,Draw.const]

/-- Two full modes compare the initial claims of the chosen transcript types (sec:intermediate). -/
theorem FF :
    trial r e c d u M N i g t o p w .full .full =
    Arc.cross u ((A₀).full (facing i o) p w) ((B₀).full (facing (!i) o) p w) := by
  refine Draw.cong _ fun a => ?_
  refine Eq.trans ?_ (Draw.const (Dirs) _)
  refine Draw.cong _ fun x => Eq.trans ?_ (Draw.const (Dirs) _)
  refine Draw.cong _ fun y => ?_
  rw [fee,full_display d i g.1 g.2.1,full_display d (!i) g.1 g.2.2]
  simp only [staff,plain,event_group]
  exact lone u _ _ (fun j => Arc.init (chain j)) (fun j => Arc.init (chain j))

#print axioms LL
#print axioms FF
end MIPStar.GapFormal.ScalePrice.First.Slot
