import Connes.GapFormal.ArcRead

/-! costfirst.tex. The two lines are independent conditional on the full point. -/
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
variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι)
  (M : Line F ι) (N : Line F κ) (D : Full F κ) (h : V F → F → F)

/-- Mean disagreement of a successful prediction with the opposite line (sec:intermediate). -/
def predict := (Pts).E fun x => (Dirs).E (see u P N x)
/-- Mean disagreement between a line payload and the transcript endpoint (sec:intermediate). -/
def align := (Pk).E fun p => (Dirs).E (meet u M D h p)

/-- Prediction disagreement is nonnegative (sec:intermediate). -/
lemma predict_nn : 0 ≤ predict u P N := Draw.nn _ fun _ => Draw.nn _ fun _ => err_nn ..
/-- Payload alignment error is nonnegative (sec:intermediate). -/
lemma align_nn : 0 ≤ align u M D h := Draw.nn _ fun _ => Draw.nn _ fun _ => err_nn ..
/-- Raw point disagreement is nonnegative (sec:intermediate). -/
lemma clash_nn : 0 ≤ Wide.clash u M N :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => Draw.nn _ fun _ => event_nn ..

/-- Average the endpoint comparison over two conditionally independent lines (sec:intermediate). -/
theorem finish :
    √((Pk).E (atEnd u P D h)) ≤ √(predict u P N)+√(Wide.clash u M N)+√(align u M D h) := by
  have a := lift3 ((Pk).product ((Dirs).product (Dirs)))
    (x:=fun t => see u P N t.1.1 t.2.2)
    (y:=fun t => hit u M N t.1.1 t.2.1 t.2.2)
    (z:=fun t => meet u M D h t.1 t.2.1) (w:=fun t => atEnd u P D h t.1)
    (fun _ => err_nn ..) (fun _ => err_nn ..) (fun _ => err_nn ..)
    (fun t => single u P M N D h t.1 t.2.1 t.2.2)
  simp only [Draw.product_E,Draw.const] at a
  simp only [Wire.uniform_prod (X:=V F) (Y:=Report F)] at a
  simpa only [Draw.const,Wire.uniform_prod (X:=V F) (Y:=Report F),predict,Wide.clash,
    align,hit,plain] using a

/-- Raw line disagreement is invariant under exchanging the players (sec:intermediate). -/
theorem clash_rev :
    Wide.clash (reverse u) N M = Wide.clash u M N := by
  unfold Wide.clash
  apply Draw.cong
  intro x
  rw [Draw.flip]
  refine Draw.cong _ fun d => Draw.cong _ fun e => ?_
  exact rev u (M (through x d)) (N (through x e)) ok ok (readAt d.2) (readAt e.2)

#print axioms finish
#print axioms clash_rev
end MIPStar.GapFormal.ScalePrice.First.Arc
