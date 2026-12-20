import Connes.GapFormal.SlotLines

/-! costfirst.tex. Realize the ideal A and C marginals with the indicated type. -/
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

/-- Line against full mode realizes the alignment test when the types match (sec:intermediate). -/
theorem LF :
    trial r e c d u M N i g t o p w .line .full =
    if t = facing (!i) o then anchor u A₀ B₀ r e c p w t else 0 := by
  by_cases k : t = facing (!i) o
  · rw [if_pos k]
    refine Draw.cong _ fun a => Draw.cong _ fun x => ?_
    refine Eq.trans ?_ (Draw.const (Dirs) _)
    refine Draw.cong _ fun y => ?_
    rw [fee,line_display,full_display d (!i),meet]
    simp only [sideRead,plain,summary,staff,← k,ite_true,event_group_right]
    exact lone u _ _ (fun b => payload r e c t p w a.1 (readAt x.2 b))
      (fun b => Arc.last (chain b))
  rw [if_neg k]
  refine Eq.trans ?_ (Draw.const (Pk) 0)
  refine Draw.cong _ fun a => Eq.trans ?_ (Draw.const (Dirs) 0)
  refine Draw.cong _ fun x => Eq.trans ?_ (Draw.const (Dirs) 0)
  refine Draw.cong _ fun y => ?_
  simp only [fee,sideRead,plain,summary,if_neg k]
  simp [event]

/-- Prefix against full mode realizes the uniform stage opening test (sec:intermediate). -/
theorem CF :
    (U Step).E (fun j => trial r e c d u M N i g t o p w (.prior j) .full) =
    prefixCost u A₀ B₀ r p w (facing (!i) o) := by
  unfold prefixCost opened trial
  refine Draw.cong (U Step) fun j => Draw.cong (Pk) fun a => ?_
  refine Eq.trans ?_ (Draw.const (Dirs) _)
  refine Draw.cong _ fun x => Eq.trans ?_ (Draw.const (Dirs) _)
  refine Draw.cong _ fun y => ?_
  rw [fee,prior_display d i,full_display d (!i)]
  simp only [staff,plain,event_group]
  rfl

#print axioms LF
#print axioms CF
end MIPStar.GapFormal.ScalePrice.First.Slot
