import Connes.GapFormal.PassCollapse

/-! sec:packed. Fields read from the two players' fine answers. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Panel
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

/-- Joint, square, reference and data readouts for one old side. The last two are read from
opposite prompts. Prefix and block words may have padding (sec:packed). -/
structure Face (Q V I C A B : Type) [AddCommGroup V] extends Tags Q V I A B where
  spin : A → V
  twin : B → Q × V
  report : V → I → C

/-- Squared losses for the joint, mirror and reference tests. The last two coordinates sum the
costs across all three blocks (sec:packed). -/
structure Charges where
  data : ℝ
  mirror : ℝ
  joint : ℝ
  spin : ℝ

/-- Combined root payment for data, mirror and block comparisons (sec:packed). -/
def Charges.total (x : Charges) :=
  (1+√2)*√x.data + (3*√x.mirror + 2*√x.joint + √2*√x.spin)

variable {Q V I C A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Face Q V I C A B) (J X : Projectors A ι) (D M : Projectors B ι)
    (R : Fin 3 → Projectors B ι) (v : ι → ℂ)

/-- Compare the joint label to its mirror reading (sec:packed). -/
def testM (a : A) (b : B) := mismatch (T.label a) (T.twin b)
/-- Compare the restricted joint outcome to a reference (sec:packed). -/
def testJ (i : Fin 3) (a : A) (b : B) := checkJ T.scheme i (T.label a) (T.twin b)
/-- Compare the spin block with its reference block (sec:packed). -/
def testX (i : Fin 3) (a : A) (b : B) := checkX T.scheme i (T.spin a) (T.twin b)
/-- Test the joint readout against the data measurement (sec:packed). -/
def testD := Travel.compare T.toTags

/-- Record the four physical comparison costs (sec:packed). -/
def fees : Charges where
  data := risk J D v (testD T)
  mirror := risk J M v (testM T)
  joint := ∑ i, risk J (R i) v (testJ T i)
  spin := ∑ i, risk X (R i) v (testX T i)

variable {J X D M R}

omit [Fintype I] in
/-- Identify the abstract recovery payment with the four physical costs (sec:packed). -/
lemma statement (hm : Apart J M) (hr : ∀ i, Apart J (R i)) (gr : ∀ i, Apart X (R i)) :
    Travel.bill T.toTags J (group X T.spin) D v (group M T.twin)
      (fun i => group (R i) T.twin) = (fees T J X D M R v).total := by
  simp only [Travel.bill,Travel.price,refsJ,refsX,readout v hm,readout v (hr _),
    readout v (gr _)]
  rfl

#print axioms statement
end MIPStar.GapFormal.ScalePrice.Panel
