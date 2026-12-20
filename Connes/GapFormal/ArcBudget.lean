import Connes.GapFormal.ArcOne

/-! costfirst.tex. Normalize both physical orders using actual pilot probabilities. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


/-- Probability of a line pilot (sec:intermediate). -/
def lineRate : ℝ := 730/2048
/-- Probability of a full transcript pilot (sec:intermediate). -/
def fullRate : ℝ := 425/2048
/-- Combined probability of the prefix pilots (sec:intermediate). -/
def prefixRate : ℝ := 459/2048
/-- Probability of the unused pilot (sec:intermediate). -/
def passRate : ℝ := 434/2048
/-- Weight of one line comparison (sec:intermediate). -/
def wP := lineRate^2/2
/-- Weight of one line against full transcript comparison (sec:intermediate). -/
def wA := lineRate*fullRate/2
/-- Weight of the full and prefix comparison (sec:intermediate). -/
def wC := fullRate*prefixRate
/-- Weight of the two full transcripts (sec:intermediate). -/
def wB := fullRate^2

/-- Cover the combined directed costs at the actual pilot probabilities (sec:intermediate). -/
lemma costs {x y a b p i j : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (h : (x+y)/2+11*p ≤ 911*p) :
    (x+11*p+21*a+656*i)+(y+11*p+21*b+656*j) ≤
      14400*((wP*p+wA*a+wC*i)+(wP*p+wA*b+wC*j)) := by
  unfold wP wA wC lineRate fullRate prefixRate
  linarith only [hp,ha,hb,hi,hj,h]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)
local notation "Pairs" => (Draw.uniform (First.Pair F))
local notation "Data" => (Draw.product (Pairs) (Wts))

/-- Weighted contribution of a single selected role (sec:intermediate). -/
def portion (d : Bool) :=
  wP*lines u M N p d+wA*anchor u M N r e c p w d+wC*prefixCost u M N r p w d

/-- Total weighted comparison for one physical ordering (sec:intermediate). -/
def ordered :=
  portion u M N r e c p w false+portion u M N r e c p w true+wB*startCost u M N p w

/-- Average the two physical orders over address pairs and weights (sec:intermediate). -/
def ideal := (Data).E fun x => (ordered u M N r e c x.1 x.2+
  ordered (reverse u) N M r e c x.1 x.2)/2

/-- Require the decoder and prediction prices to be paid by line disagreement (sec:intermediate). -/
def Covers : Prop := ∀ (d : Bool) (x : Addr F),
  let t := Wide.clash u (M.line d x) (N.line d x)
  let f := (miss u (P d x)+miss (reverse u) (Q d x))/2
  let a := (predict u (P d x) (N.line d x)+predict (reverse u) (Q d x) (M.line d x))/2
  f+7*a+11*t ≤ 911*t

/-- Bound both oriented partial costs by their contributions to the pilot mixture
(sec:intermediate). -/
theorem account (h : Covers u M N P Q) (d : Bool) :
    partialCost u M N P r e c p w d+partialCost (reverse u) N M Q r e c p w d ≤
    14400*(portion u M N r e c p w d+portion (reverse u) N M r e c p w d) := by
  simp only [partialCost,portion,lines,clash_rev]
  refine costs (clash_nn ..) (align_nn ..) (align_nn ..) (opened_nn ..) (opened_nn ..) ?_
  simp only [failureCost,inferred]
  have k := h d (key d p)
  dsimp only at k
  linarith only [k]

#print axioms account
end MIPStar.GapFormal.ScalePrice.First.Arc
