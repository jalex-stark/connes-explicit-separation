import Connes.GapFormal.AllComparisons
import Connes.GapFormal.EnlargeLedger

/-! Dinur/paper/costdecode.tex eq:target. State failure and successful
disagreement using general effects on the original Hilbert spaces. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Enlarge
open BridgePath

variable {ι κ L D X : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype L] [Fintype D] [Fintype X]
    (l : Dilation L ι ι) (r : Dilation L κ κ)
variable (M : POVM L ι) (N : POVM L κ) (s : L → Bool) (u : ι × κ → ℂ)

/-- Sum the effects of all failed decoder outcomes. -/
def stop := ∑ i, if !(s i) then M.E i else 0

/-- Average decoder rejection on the two original spaces. -/
def fail := (pair u (stop M s) 1+pair u 1 (stop N s))/2

/-- Compression condition for a projective realization of a decoder POVM. -/
def Pull (P : Projectors L (Fin l.n)) := ∀ i, l.Wᴴ*P.E i*l.W = M.E i

/-- Realize a decoder on the fixed dilation space. -/
theorem realize : ∃ P, Pull l M P := by
  obtain ⟨P,h⟩ := l.refine 1 M.E (fun i => (M.posSemidef i).nonneg)
    (by rw [M.sum_eq_one,Bridge.gram,conjTranspose_one,Matrix.one_mul])
  exact ⟨P,by simpa only [Pull,Matrix.mul_one] using h⟩

variable {l r M N}
  {P : Projectors L (Fin l.n)} {Q : Projectors L (Fin r.n)}
  (hp : Pull l M P) (hq : Pull r N Q)

include hp in
/-- Compressing the dilated failure projection gives the sum of failed effects. -/
lemma Pull.stop_eq : l.Wᴴ*Decoder.failure P s*l.W = stop M s := by
  simp only [Decoder.failure,BridgeWalsh.select,Matrix.mul_sum,Matrix.sum_mul,stop]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact hp i
  · rw [Matrix.mul_zero,Matrix.zero_mul]

include hp hq in
/-- Dilated failure energies equal the original POVM failure mass. -/
lemma fail_eq :
    (N₂ (Decoder.failL P s *ᵥ vec l r u)+N₂ (Decoder.failR Q s *ᵥ vec l r u))/2 =
    fail M N s u := by
  rw [(Decoder.left_orth P s).energy,(Decoder.right_orth Q s).energy]
  change (pair (vec l r u) (Decoder.failure P s) 1+
    pair (vec l r u) 1 (Decoder.failure Q s))/2 = _
  rw [vec,pair_factor,pair_factor,Pull.stop_eq _ hp,Pull.stop_eq _ hq,
    Matrix.mul_one,Matrix.mul_one,l.iso,r.iso]
  rfl

variable {F : Type} [Fintype F] [DecidableEq F] [DecidableEq D]
  (b : D) (A : Lens D ι) (B : Lens D κ) (f : L → F) (g : D → F)

/-- Successful left decoder disagreement with a right report. -/
def wrongL := ∑ i, ∑ j, if Stack.disagree s (fun _ => true) f g i j then
  pair u (M.E i) (B.E j) else 0

/-- Successful right decoder disagreement with a left report. -/
def wrongR := ∑ i, ∑ j, if Stack.disagree (fun _ => true) s g f i j then
  pair u (A.E i) (N.E j) else 0

include hp in
/-- Transfer left success disagreement back through the dilation. -/
theorem wrong_left (r : Dilation L κ κ) :
    N₂ (Stack.mismatch P (extend r b B).toProjectors s (fun _ => true) f g *ᵥ vec l r u) =
    wrongL (M:=M) s u B f g := by
  simp only [Stack.mismatch_event,event,vec,pair_factor,compressed,show
    ∀ i, l.Wᴴ*P.E i*l.W = M.E i from hp,wrongL]

include hq in
/-- Transfer right success disagreement back through the dilation. -/
theorem wrong_right (l : Dilation L ι ι) :
    N₂ (Stack.mismatch (extend l b A).toProjectors Q (fun _ => true) s g f *ᵥ vec l r u) =
    wrongR (N:=N) s u A f g := by
  simp only [Stack.mismatch_event,event,vec,pair_factor,compressed,show
    ∀ i, r.Wᴴ*Q.E i*r.W = N.E i from hq,wrongR]

end Enlarge

/-! Dinur/paper/costdecode.tex eq:target and eq:cutoff. The two
needed local inequalities for the same POVMs on the original spaces. -/
variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler

variable (a : Sampler d X R)

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq0 : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq0) f.price ι κ)
open Real Enlarge

variable [Fintype L] [DecidableEq F] (c : Claims d D R) (p : a.PointTest c V)
  (M : A → POVM L ι) (N : A → POVM L κ)

/-- Mean prediction error of the two original decoder POVMs against the line reports. -/
def predError (i : T) (u : ι × κ → ℂ) :=
  a.data.E fun z => (a.through i z).E fun y =>
    (wrongR (N:=N (d.addr i)) (d.ok (d.addr i)) u (S.P y)
      (c.truth i z (Fin.last 18)) (p.value i z)+
     wrongL (M:=M (d.addr i)) (d.ok (d.addr i)) u (S.Q y)
      (c.truth i z (Fin.last 18)) (p.value i z))/2

/-- Both laws refer to the actual verifier. Testing more equalities can be handled by
monotonicity in its two rejection probabilities. -/
structure Recovery : Prop where
  loss : ∀ i u, Enlarge.fail (M i) (N i) (d.ok i) u ≤ (a.atAddr i).jointCost S u
  cutoff : ∀ i u, (1-W.cutoff)*√(a.predError S c p M N i u) ≤
    √2*W.lineCut*√((a.loc i).pointCost S u)+
    W.cutoff*√(Enlarge.fail (M (d.addr i)) (N (d.addr i)) (d.ok (d.addr i)) u)

variable [Fintype F] [DecidableEq D] (b : D)
  (l : Dilation L ι ι) (r : Dilation L κ κ)
  {P : A → Projectors L (Fin l.n)} {Q : A → Projectors L (Fin r.n)}
  (hp : ∀ i, Pull l (M i) (P i)) (hq : ∀ i, Pull r (N i) (Q i))

omit [Fintype F] [DecidableEq F] in
/-- Lift a chosen family of centers through both isometries. -/
theorem moved_centers {C : A → ι × κ → ℂ} (hc : a.Centers S C) :
    a.Centers (bigger l r b S) (fun i => vec l r (C i)) := by
  constructor
  · intro i
    rw [Enlarge.joint,Enlarge.costs]
    exact hc.joint i
  · intro i
    simp only [LocalTests.varAt,LocalTests.mid,middle,diff,len,variation]
    exact hc.move i
  · intro i
    simp only [LocalTests.lineMid,middle,diff,len,costs]
    exact hc.line i

include hp hq

omit [Fintype F] [DecidableEq D] [DecidableEq F] [Nonempty X] in
/-- Recover the original failure payment by compression. -/
lemma failure_pull (i) (u) :
    failureAt P Q d i (vec l r u) = Enlarge.fail (M i) (N i) (d.ok i) u :=
  fail_eq _ _ (hp _) (hq _)

/-- Recover the original prediction error by compression. -/
lemma wrong_pull (i) (u) :
    a.extraAt (bigger l r b S) P Q c p i (vec l r u) = a.predError S c p M N i u := by
  refine a.data.cong fun z => Draw.cong _ fun y => ?_
  unfold extraR extraL
  rw [bigger]
  simp only
  rw [wrong_right _ _ (hq (d.addr i)) b (S.P y) _ _ l,
    wrong_left _ _ (hp (d.addr i)) b (S.Q y) _ _ r]

/-- Transfer both decoder estimates to the common projective realization. -/
theorem recovery_pull {C : A → ι × κ → ℂ} (h : a.Recovery S c p M N) :
    a.DecoderLoss (bigger l r b S) P Q (fun i => vec l r (C i)) ∧
    a.Cutoff (bigger l r b S) P Q c p := by
  constructor
  · intro i
    rw [failure_pull M N l r hp hq,Enlarge.joint]
    exact h.loss _ _
  · intro i
    dsimp only [pure,LocalTests.lineMid]
    rw [middle,wrong_pull a S c p M N b l r hp hq,failure_pull M N l r hp hq,
      LocalTests.pointCost,same_reject]
    exact h.cutoff _ _

end

/-! Dinur/paper/costscaleprice.tex. Reduce the terminal estimate
to recovery by ordinary POVMs on the two original local spaces, with
no commuting assumptions on any same-party tests (sec:scaleprice). -/
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)
open Enlarge SecantRun

variable [Nonempty D] [Fintype L] [Nonempty L] [Fintype F] [DecidableEq F]
  (c : Claims d D R) (p : a.PointTest c V)
variable {Y U Z H B : Type} [Fintype Y] [Fintype U] [Fintype Z] [Fintype H]
  [Fintype B] [DecidableEq Y] [DecidableEq B]
variable (h : a.PrefixRules c V Y U Z H B)

/-- Enough to construct both local POVMs on any original spaces, using the same POVMs at all
initial, prefix, final and line comparisons. -/
def Recovers : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
    (E : Exposure (a.menu.game V q hq) f.price ι κ),
    ∃ M N, a.Recovery E c p M N

include h
variable (hs : d.Sound) (ha : a.Valid) (hi : a.Initial c V) (hx : a.Passive V)
include hs ha hi hx

/-- Obtain detection by dilating the chosen POVMs once for all comparisons. -/
theorem detect_povm (g : Tuning f) (sep : Signal.Separate S) {M N}
    (u : a.Recovery S c p M N) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) := by
  classical
  obtain ⟨C,hc⟩ := a.centers S ha hx
  obtain ⟨l⟩ := BridgePVM.dilation L ι ι
  obtain ⟨r⟩ := BridgePVM.dilation L κ κ
  choose P hp using fun i => realize l (M i)
  choose Q hq' using fun i => realize r (N i)
  let b := Classical.arbitrary D
  obtain ⟨hm,hu⟩ := a.recovery_pull S c p M N b l r hp hq' (C:=C) u
  exact smaller l r b S
    (a.all_comparisons (bigger l r b S) P Q c p h g (Enlarge.prices l r b S sep)
      hs ha (a.moved_centers S b l r hc) hm hi hu)

/-- Use the recovery guarantee to prove each of the three direct estimates. -/
theorem estimates (u : a.Recovers c p) (i : Fin 3) :
    a.menu.Estimate V (rowSigns i).1.le (fees i).price (rates i) (SecantRun.prices i) := by
  apply Menu.estimate_of_detection _ (fees i).sep
  intro U K _ _ _ _ E sep
  obtain ⟨M,N,hm⟩ := u U K E
  exact a.detect_povm E c p h hs ha hi hx (tuned i) sep hm

/-- sec:scaleprice. Pull recovery back to the initial spaces and apply all three prices to the
same trial. -/
theorem from_recovery_trial (o : a.Rational) (code : Codec widths X D)
    (w : a.menu.Profile code.kind) (cmp : Comparison (a.menu.physical V))
    (mir : Mirrors V) (seen : Visible (a.menu.physical V) code code)
    (u : a.Recovers c p) :
    HasTrial :=
  Menu.from_estimates_trial ha.menu_valid o.odds code w cmp mir seen (fun i => (fees i).price)
    (a.estimates c p h hs ha hi hx u)

end Sampler

end MIPStar.GapFormal.ScalePrice
