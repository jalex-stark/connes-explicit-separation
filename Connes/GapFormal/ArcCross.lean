import Connes.GapFormal.ArcSide

/-! costtranscript.tex eq:ends. The initial comparison on both full prompts. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι) (Q : Projectors (Outcome F) κ)
  (U : Full F ι) (D : Full F κ) (a b : Outcome F → F)

/-- Compare the initial claims on both full transcripts (eq:ends). -/
def cross := (Pk).E fun z => err u (U z) (D z) ok ok init init
/-- The initial cross comparison error is nonnegative (eq:ends). -/
lemma cross_nn : 0 ≤ cross u U D := Draw.nn _ fun _ => err_nn ..

/-- Use the two initial comparisons to control disagreement of the target values (eq:ends). -/
theorem both :
    err u P Q Option.isSome Option.isSome a b ≤
      99/100*(41/20*start u P D a+41/20*start (reverse u) Q U b+100*cross u U D) := by
  apply pair_tariff (start_nn ..) (start_nn ..) (cross_nn ..)
  have k := lift3 (Pk)
    (w:=fun _ => err u P Q Option.isSome Option.isSome a b)
    (x:=fun z => err u P (D z) Option.isSome ok a init)
    (y:=fun z => err u (U z) (D z) ok ok init init)
    (z:=fun z => err (reverse u) Q (U z) Option.isSome ok b init)
    (fun _ => err_nn ..) (fun _ => err_nn ..) (fun _ => err_nn ..)
    (fun z => by dsimp only; rw [rev]; exact three u P Q (U z) (D z) _ _ _ _ _ _)
  rw [Draw.const] at k
  exact k

#print axioms both
end MIPStar.GapFormal.ScalePrice.First.Arc
