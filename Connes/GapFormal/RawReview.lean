import Connes.GapFormal.RawCloud

/-! costgrove.tex. A decoded label agrees everywhere with one report on each line. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}

/-- Require an exact raw report for the restriction of each label to each line (sec:grove). -/
structure Review (s : Slots e L T) (N : Instruments F κ) (f : A → Point F → F)
    (B : Type) [Fintype B] extends Probe s N B where
  exact_read : ∀ a w, ∃ b, ∀ i, read w i b = f a (s.atPt w i)

namespace Review
variable {N : Instruments F κ} (d : Review s N f B) (a : A)

omit [Fintype A] in
/-- An answer agrees with a label either everywhere or with small probability (sec:grove). -/
lemma rare (w : L) (b : B) :
    let r := Grove.rate (Par) (fun t => decide (d.read w t b = f a (s.atPt w t)))
    r ≤ err ∨ r = 1 := by
  obtain ⟨c,k⟩ := d.exact_read a w
  simp only [Grove.rate,← k,decide_eq_true_eq]
  by_cases h : b = c
  · right; simp only [h,if_true,Draw.const]
  exact Or.inl (d.collision w b c h)

/-- Build the raw parameter tests from the physical measurement (sec:grove). -/
def screen (ι : Type) [Fintype ι] [DecidableEq ι] (d : Review s N f B)
    (a : A) : Cloud L T B (ι × κ) where
  gate w := {
    p := (Par)
    Q := (Actor.right ι).pvm (d.Q w)
    hit t b := decide (d.read w t b = f a (s.atPt w t))
    few := d.rare a w }
  uniform _ := rfl

omit [Fintype A] in
/-- Identify each parameter test with the corresponding lifted scalar effect (sec:grove). -/
lemma single (w : L) (t : T) :
    ((d.screen ι a).gate w).test t =
      (BR).op (((scan e N).P (s.atPt w t) (s.prompt w t)).E (f a (s.atPt w t))) := by
  rw [d.observed]
  simp only [screen,Gate.test,BridgeWalsh.select,Actor.pvm,HS.coarse,
    BridgeHybrid.group,BridgeHybrid.part,map_sum,decide_eq_true_eq]
  exact sum_congr rfl fun b _ => by split <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- Transfer a raw line average to the original point and prompt distribution (sec:grove). -/
lemma across (s : Slots e L T) (G : Point F → Line F → Op ι) :
    mix (Lns).w (fun w => mix (Par).w fun t => G (s.atPt w t) (s.prompt w t)) =
    mix (Pts).w (fun z => mix (e.lines z).w (G z)) := by
  ext i j
  apply Complex.ext
  · simp only [m_re]; exact (s.incidence fun z w => (G z w i j).re).symm
  · simp only [m_im]; exact (s.incidence fun z w => (G z w i j).im).symm

omit [Fintype A] in
/-- The mean raw test is the lifted prediction effect (sec:grove). -/
lemma screen_mean :
    mix (Lns).w (fun w => ((d.screen ι a).gate w).M) =
    (BR).op (prediction (scan e N) f a) := by
  change mix (Lns).w (fun w => mix (Par).w (fun t => ((d.screen ι a).gate w).test t)) = _
  simp only [single,Actor.mix_op]
  rw [across s (G:=fun x w => ((scan e N).P x w).E (f a x))]
  rfl

omit [Fintype A] in
/-- Compute the overall sampled response by applying the prediction (sec:grove). -/
lemma response_mean :
    (d.screen ι a).overall v = (BR).op (prediction (scan e N) f a) *ᵥ v := by
  rw [← screen_mean d a,apply_mix]
  rfl

omit [Fintype A] in
/-- The mean raw cost equals the pairing with prediction failure (sec:grove). -/
lemma screen_cost :
    (d.screen ι a).cost v = pair v 1 (missLabel (scan e N) f a) := by
  have g := m_ip (Lns) (fun w => ((d.screen ι a).gate w).J) v v
  rw [show (d.screen ι a).cost v = _ from g.symm]
  simp only [Gate.J,m_sub,m_const,screen_mean,missLabel]
  change _ = ip v ((BR).op (1 - prediction (scan e N) f a) *ᵥ v)
  rw [map_sub,map_one]

end Review
#print axioms Review.single
#print axioms Review.response_mean
#print axioms Review.screen_cost

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
