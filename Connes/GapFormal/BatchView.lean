import Connes.GapFormal.RemoteView

/-! Dinur/paper/costweighted.tex eq:bothC. Construct the remote
batch view on the true law conditional on the hidden point. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (p : Draw A) (k : A → FunctionSet F)
  (V : A → Projectors Seven ι) (m : Masks F)
  (law : ∀ f, p.E (fun x => f (k x)) = m.random.E f)

include law in
/-- The centered readout satisfies the operator sum of squares bound (eq:bothC). -/
lemma Rj_bound : ∑ a, (Rj p k V a)^2 ≤ 1 := by
  have e (a : F) := Rj_star p k V a
  apply form_le (by simp only [conjTranspose_sum,conjTranspose_pow,e]) conjTranspose_one
  intro u
  rw [sum_mulVec,ip_sum_r,one_mulVec,ip_self]
  exact (sum_congr rfl fun a _ => form_sq (e a) u).le.trans (bessel p k V m law u)

omit [Fintype F] in
/-- A common commuting operator commutes with the centered readout (eq:bothC). -/
lemma Rj_comm {D : Op ι} (h : ∀ x c, Commute D ((V x).E c)) (a : F) :
    Commute D (Rj p k V a) := by
  have g (x : A) : Commute D (centered (V x) (k x a)) := by
    unfold Commute SemiconjBy centered
    rw [Matrix.mul_sub,Matrix.sub_mul,(h x _).eq,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul]
  unfold Commute SemiconjBy Rj
  rw [Matrix.mul_smul,Matrix.smul_mul,(mix_comm p _ g).eq]

/-- Conditional centered readouts form a valid view (eq:bothC). -/
lemma view_valid (S : Scan F ι) (q : Point F → Draw A)
    (h : ∀ x d, side S ((V x).E d))
    (law : ∀ z f, (q z).E (fun x => f (k x)) = m.random.E f) :
    Valid S (fun z => Rj (q z) k V) where
  herm z a := Rj_star (q z) k V a
  bound z := Rj_bound (q z) k V m (law z)
  remote z a y w c := (Rj_comm (q z) k V
    (D:=(S.P y w).E c) (fun x d => (h x d y w c).symm) a).symm

namespace BatchView
open Curve
variable [Field F] (b : Codes.Bundle F)
  (Q : Batch F → Projectors Digest ι) (h : m.Fits b)

/-- A batch paired with its hidden slot index (eq:bothC). -/
abbrev Sample (F : Type) := Batch F × Fin 12
/-- Draw an actual batch and an independent uniform slot (eq:bothC). -/
def draw := (bunch F b.law).product (Draw.uniform (Fin 12))
/-- Point tested at the sampled slot (eq:bothC). -/
def point (x : Sample F) := member b.slots x.1 x.2
/-- Hash function applied at the sampled slot (eq:bothC). -/
def key (x : Sample F) := b.hash x.1.2.2 x.2
/-- Measurement of the sampled slot of the report (eq:bothC). -/
def report (x : Sample F) := slotView (Q x.1) x.2

include h in
/-- The hidden point and its hash have the required product law (eq:bothC). -/
lemma conditionalLaw : Lawful (draw b) (point b) (key b) m.random := by
  intro f
  rw [draw,Draw.product_E]
  exact Hash.marginal b m h f

/-- Condition the batch and slot on the point being tested (eq:bothC). -/
def posterior (z : Point F) := givenAt (draw b) (point b) (key b) m.random (conditionalLaw m b h) z

/-- Build the batch view from the conditional centered readouts (eq:bothC). -/
def view : View F ι := fun z => Rj (posterior m b h z) (key b) (report Q)

set_option maxHeartbeats 180000 in
omit [Field F] in
/-- Slot measurement effects commute with the primary line outcomes (eq:bothC). -/
lemma slot_side (S : Scan F ι) (g : ∀ t, S.free (Q t)) (x : Sample F) (d : Seven) :
    side S ((report Q x).E d) := by
  intro y w c
  exact (coarse_comm (fun v : Digest => v x.2) (Q x.1)
    (D:=(S.P y w).E c) (fun u => (g x.1 u y w c).symm) d).symm

set_option maxHeartbeats 200000 in
/-- The actual batch gives a valid remote view (eq:bothC). -/
theorem valid (S : Scan F ι) (g : ∀ t, S.free (Q t)) :
    Valid S (view m b Q h) := by
  unfold view
  exact view_valid (key b) (report Q) m S (posterior m b h) (slot_side Q S g)
    (key_law (draw b) (point b) (key b) m.random (conditionalLaw m b h))

#print axioms Rj_bound
#print axioms valid
end BatchView
end Channel
end MIPStar.GapFormal.ScalePrice
