import Connes.HalfGap.Base
import Connes.HalfGap.Game.Abstention
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Compared
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Crossing
import Connes.HalfGap.Game.Exclusive
import Connes.HalfGap.Game.GrovePlayer
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff
import Connes.HalfGap.Game.Together
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Separate the line stack and both orientations of spread about the midpoint. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open ScalePrice.Stack
open Settlement
variable (i : Addr W)

def oppositeGap := (e.localTests i).P.E (fun z => N₂ (S.u z.1-S.v z.2))

def fullStack := e.onP fun z w v =>
  dual S (line i w) (line i v) (atLine e z) (atLine e z)/2

def lightU := (e.localTests i).line.spread S.u (lineMid S i)

def lightV := (e.localTests i).line.spread S.v (lineMid S i)

omit [DecidableEq F] in
lemma opposite_nn : 0 ≤ oppositeGap S i :=
  Draw.nn _ fun _ => sq_nonnegative _

lemma spread_cap (t : Pool.Valid (e.localTests i)) :
    √((lightU S i+lightV S i)/2) ≤ Settlement.root*√(oppositeGap S i) := by
  have e := ScalePrice.midpoint_var S.u S.v t.lines (by norm_num [HalfGap.W.s₀])
  change (1-HalfGap.W.s₀)*2*((lightU S i+lightV S i)/2) ≤ oppositeGap S i at e
  have h := Settlement.root_pos
  rw [sqrt_le_iff,mul_pow,Settlement.root_sq,sq_sqrt (opposite_nn S i)]
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) Settlement.gap)]
  linarith only [e]

lemma stack_decomposition (r : Exterior.Rates) :
    stackFee S i r = fullStack S i+r.b/2*oppositeGap S i := by
  unfold stackFee fullStack oppositeGap
  rw [primary_E']
  simp only [onP,dual_blocks,depth,pMiss,outputMiss,Draw.add,Draw.scale]

lemma fullStack_nn : 0 ≤ fullStack S i := by
  unfold fullStack onP
  refine Draw.nn _ fun z => Draw.nn _ fun w => Draw.nn _ fun v => ?_
  dsimp only
  rw [dual_blocks]
  exact div_nonneg (add_nonneg (add_nonneg (sq_nonnegative _) (sq_nonnegative _))
    (sq_nonnegative _)) (by norm_num)

lemma stack_budget (v : r.Valid d n price) : 0 ≤ stackFee S i r := by
  rw [stack_decomposition]
  exact add_nonneg (fullStack_nn S i) (mul_nonneg (half_pos v.b).le (opposite_nn S i))
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Transport the primary decoder bound to the ordinary midpoint. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open ScalePrice (coin coin_E)
open ScalePrice.Decoder Settlement
variable (i : Addr W) {f : Settlement.Form} {C : ι × κ → ℂ}

omit [Fintype W] [Nonempty W] [DecidableEq F] in
lemma blank_move (u v : ι × κ → ℂ) :
    √(blank P Q b i u) ≤ √(blank P Q b i v)+√(N₂ (u-v)) := by
  let J : Bool → Op (ι × κ) := fun o =>
    if o then failR (Q i) b.ok else failL (P i) b.ok
  have e (o) : Orth (J o) := by
    cases o
    · exact left_orth _ _
    · exact right_orth _ _
  have h := coin.lift_add (f:=fun o => N₂ (J o *ᵥ u))
    (u:=fun o => N₂ (J o *ᵥ v)) (v:=fun _ => N₂ (u-v))
    (fun o => ScalePrice.Sampler.orth_drift (e o) u v)
    (fun _ => sq_nonnegative _) (fun _ => sq_nonnegative _)
  rw [coin.const] at h
  simpa only [coin_E,J,Bool.false_eq_true,if_false,if_true,blank] using h

lemma primary_nn : 0 ≤ primaryLoss S i (lineMid S i) :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

def threshold (X : ℝ) := (1+√Settlement.h+√(2*HalfGap.W.s₀/(1-HalfGap.W.s₀)))*
  √(primaryLoss S i (lineMid S i))+Settlement.cutoff*√X

/-- The local decoder estimates required at this address. -/
structure Decoded (C : ι × κ → ℂ) (l : ℝ) : Prop where
  mixed : blank P Q b i C ≤ mixedLoss S i C
  singles : Wire.Protocol.singles S P Q b i ≤ l
  sharp : (1-Settlement.cutoff)*√l ≤ threshold S i (blank P Q b i (lineMid S i))
variable {S P Q b i} {l : ℝ} (a : f.Valid d n r)
  (v : r.Valid d n price) (s : Selected S i d n r f.G C)
  (u : Decoded S P Q b i C l)
include a s u

theorem Decoded.pure :
    √(blank P Q b i (lineMid S i)) ≤ (1+f.G)*√(allowance S i r n) := by
  have h := blank_move P Q b i (lineMid S i) C
  refine (h.trans (add_le_add (sqrt_le_sqrt (u.mixed.trans s.loss))
    (sqrt_le_sqrt s.near))).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _),sqrt_sq a.Gpos,add_mul,one_mul]

theorem Decoded.credit :
    √l ≤ f.c*√(primaryLoss S i (lineMid S i))+f.a*√(allowance S i r n) := by
  have e := u.sharp
  unfold threshold at e
  apply le_of_mul_le_mul_left _ (show 0 < 1-Settlement.cutoff by norm_num [Settlement.cutoff])
  have h₁ := mul_le_mul_of_nonneg_right a.cmin
    (sqrt_nonneg (primaryLoss S i (lineMid S i)))
  have h₂ := mul_le_mul_of_nonneg_right a.amin (sqrt_nonneg (allowance S i r n))
  have h₃ := mul_le_mul_of_nonneg_left (Decoded.pure a s u)
    (show 0 ≤ Settlement.cutoff by norm_num [Settlement.cutoff])
  linarith only [e,h₁,h₂,h₃]
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Price the final accepted-label mismatch using the dual test on this address pair. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open Settlement
variable (i : Pair (Addr W))
local notation "a₀" => front i
local notation "m₀" => lineMid S a₀

def summary (M l : ℝ) : Side where
  finalLoss := lastMiss S P Q b i
  tested := M
  primary := fullStack S a₀
  caught := caught S i
  moved := traveled S i
  variance := (lightU S a₀+lightV S a₀)/2
  spread := (lightU S a₀+lightV S a₀)/2
  failure := blank P Q b a₀ m₀
  wrong := l
variable {S P Q b i} {f : Settlement.Form} {C : ι × κ → ℂ} {l M : ℝ}

theorem charge_last (a : f.Valid d n r) (v : r.Valid d n price) (beta : 0 < d.β)
    (t : Pool.Valid (e.localTests a₀))
    (te : caught S i+r.a*traveled S i ≤ r.A*paidA S i n.ka)
    (s : Selected S a₀ d n r f.G C) (u : Decoded S P Q b a₀ C l)
    (test : (summary S P Q b i M l).Good) :
    LocalPay S P Q b i d n C := by
  have hα : 0 ≤ d.alpha := by unfold Column.alpha; positivity
  have hp : fullStack S a₀+r.b*√(oppositeGap S a₀)^2/2 ≤ stackFee S a₀ r := by
    rw [stack_decomposition,sq_sqrt (opposite_nn S a₀)]
    exact le_of_eq (by ring)
  have cp := Decoded.credit a s u
  have hz : singles S P Q b a₀ ≤
      (f.c*√(primaryLoss S a₀ m₀)+f.a*√(allowance S a₀ r n))^2 :=
    u.singles.trans (Real.sqrt_le_iff.mp cp).2
  have hw := spread_cap S a₀ t
  have e := Side.rated test a v hα (paidA_nn S i v.fullpos.le) (stack_budget S a₀ v) hz
    te hp hw hw (Decoded.pure a s u) cp
  rw [sq_sqrt (allowance_nn S a₀ v),sq_sqrt (primary_nn S a₀)] at e
  have k := mul_le_mul_of_nonneg_left u.mixed v.cm
  have p := s.priced
  unfold lastCost at p
  simp only [summary] at e
  unfold LocalPay
  linarith only [e,k,p]

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Preserve the local bill and the selected center on decoder dilation spaces. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open Connes.Dinur Connes.Dinur.BridgePath ScalePrice.Enlarge
variable (l₁ : Dilation L ι ι) (l₂ : Dilation L κ κ)
  (i : Addr W) (a : Pair (Addr W)) (C : ι × κ → ℂ)
local notation "baseR" => Classical.arbitrary (Reply F)
local notation "T₁" => bigger l₁ l₂ baseR S
local notation "liftV" => ScalePrice.Enlarge.vec l₁ l₂

lemma line_grow : lineMid T₁ i = liftV (lineMid S i) :=
  Padding.center l₁ l₂ baseR S _

lemma primary_grow : primaryLoss T₁ i (liftV C) = primaryLoss S i C := by
  simp only [primaryLoss,pMiss,Padding.compare,len]

lemma joint_grow : mixedLoss T₁ i (liftV C) = mixedLoss S i C := by
  simp only [mixedLoss,primary_grow,jointLoss,jMiss,jBack,Padding.compare,len]

lemma stack_grow (r : Exterior.Rates) : stackFee T₁ i r = stackFee S i r := by
  simp only [stackFee,pMiss,outputMiss,Padding.depth_eq]

lemma paid_grow (k : ℝ) : paid T₁ k = paid S k := by
  funext z
  rw [paid,paid,localBill,localBill,same_loss]
  rfl

lemma allowance_grow (r : Exterior.Rates) (n : Invoice) :
    allowance T₁ i r n = allowance S i r n := by
  simp only [allowance,paidP,paidJ,paidI,paid_grow]
  rfl

lemma payment_grow (n : Invoice) : payment T₁ i n = payment S i n := by
  simp only [payment,paidP,paidJ,paidI,paid_grow]
  rfl

lemma address_grow (n : Invoice) : totalPay T₁ n = totalPay S n := by
  simp only [totalPay,addressPay,paid_grow]
  rfl

theorem selected_grow {G : ℝ} (h : Selected S i d n r G C) :
    Selected T₁ i d n r G (liftV C) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [mixed,turbulence,Padding.center,Padding.variation,ScalePrice.Enlarge.diff,len]
    exact h.displaced
  · rw [line_grow,ScalePrice.Enlarge.diff,len,allowance_grow]
    exact h.near
  · rw [joint_grow,allowance_grow]
    exact h.loss
  · rw [lastCost,joint_grow,allowance_grow,line_grow,primary_grow,stack_grow,payment_grow]
    exact h.priced
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Preserve image projections in both placements of a line and a full prompt. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open Connes.Dinur Connes.Dinur.BridgePath ScalePrice.Enlarge
variable (l₁ : Dilation L ι ι) (l₂ : Dilation L κ κ)
  (i : Addr W) (a : Pair (Addr W)) (C : ι × κ → ℂ)
local notation "baseR" => Classical.arbitrary (Reply F)
local notation "T₁" => bigger l₁ l₂ baseR S
local notation "liftV" => ScalePrice.Enlarge.vec l₁ l₂

lemma left_u (x : Prompt (Addr W) F) : (T₁).u x = liftV (S.u x) := rfl

lemma right_v (x : Prompt (Addr W) F) : (T₁).v x = liftV (S.v x) := rfl

lemma left_k (z : Packet F) :
    cutL T₁ a z *ᵥ liftV C = liftV (cutL S a z *ᵥ C) :=
  ScalePrice.Enlarge.left l₁ l₂ _ _

lemma right_k (z : Packet F) :
    cutR T₁ a z *ᵥ liftV C = liftV (cutR S a z *ᵥ C) :=
  ScalePrice.Enlarge.right l₁ l₂ _ _

lemma move_grow : traveled T₁ a = traveled S a := by
  simp only [traveled,moveL,moveR,left_u,right_v,ScalePrice.Enlarge.diff,left_k,right_k,len]

lemma caught_grow : caught T₁ a = caught S a := by
  simp only [caught,caughtL,caughtR,aBack,aMiss,left_u,right_v,Padding.compare,
    left_k,right_k,len]

lemma paidA_grow (k : ℝ) : paidA T₁ a k = paidA S a k := by
  simp only [paidA,paid,localBill,same_loss]
  rfl

theorem guard_grow (g : Neutral S e.silent e.silent) (v : r.Valid d n price) :
    caught T₁ a+r.a*traveled T₁ a ≤ r.A*paidA T₁ a n.ka := by
  rw [caught_grow,move_grow,paidA_grow]
  exact guard_payment a v g

lemma lightU_grow : lightU T₁ i = lightU S i := by
  simp only [lightU,line_grow,Draw.spread,left_u,ScalePrice.Enlarge.diff,len]

lemma lightV_grow : lightV T₁ i = lightV S i := by
  simp only [lightV,line_grow,Draw.spread,right_v,ScalePrice.Enlarge.diff,len]

lemma fullStack_grow : fullStack T₁ i = fullStack S i := by
  simp only [fullStack,ScalePrice.Stack.dual_blocks,sub_mulVec,one_mulVec,
    left_u,right_v,ScalePrice.Enlarge.diff,Padding.event_vec,len]
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! All requirements on a fixed pair of local POVMs before the common dilation. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open Connes.Dinur Connes.Dinur.BridgePath ScalePrice.Enlarge
variable (l₁ : Dilation L ι ι) (l₂ : Dilation L κ κ)
  (i : Addr W) (a : Pair (Addr W)) (C : ι × κ → ℂ)
local notation "baseR" => Classical.arbitrary (Reply F)
local notation "T₁" => bigger l₁ l₂ baseR S
local notation "liftV" => ScalePrice.Enlarge.vec l₁ l₂
open ScalePrice.Decoder Settlement
variable (M : POVM L ι) (N : POVM L κ)

/-- Predicate read at the terminal boundary of the full comparison. -/
def endpoint (a : Pair (Addr W)) (z : Packet F) :=
  HS.fails b.ok (e.tell a z (Fin.last 16)) (b.truth a z (Fin.last 16))

def lastR := (data F).E fun z =>
  Padding.mass M (S.Q (full a z)).toProjectors (S.v (full a z)) (endpoint b a z)

def lastL := (data F).E fun z =>
  Padding.mass N (S.P (full a z)).toProjectors (reverse (S.u (full a z))) (endpoint b a z)

def record (Z l : ℝ) : Side where
  finalLoss := (lastL S b a N+lastR S b a M)/2
  tested := Z
  primary := fullStack S (front a)
  caught := caught S a
  moved := traveled S a
  variance := (lightU S (front a)+lightV S (front a))/2
  spread := (lightU S (front a)+lightV S (front a))/2
  failure := fail M N b.ok (lineMid S (front a))
  wrong := l

/-- The required decoder on the original two Hilbert spaces. The endpoint
and game mode are additional data used by the full question only. -/
structure Recovery (l : ℝ) : Prop where
  mixed : ∀ u, fail M N b.ok u ≤ mixedLoss S i u
  alone : Padding.soloCost M N b.ok (lineMid S i) ≤ l
  sharp : (1-Settlement.cutoff)*√l ≤ threshold S i (fail M N b.ok (lineMid S i))
  claim : ∀ j, front j = i → ∃ z, (record S b j M N z l).Good

def Supplies (S : Exposure (e.menu.game e.verify q hq) price ι κ) (b : e.Ledger L) :=
  ∀ i, ∃ M N l, Recovery S b i M N l

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Only one decoder succeeds with probability at most four times the prediction loss.
-/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open ScalePrice.Decoder ScalePrice.Enlarge Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f) (v : ι × κ → ℂ)

lemma stopped : Enlarge.stop m.measurement Option.isSome = m.failure := by
  simp [Enlarge.stop,Player.measurement]

theorem actual_fail :
    Enlarge.fail m.measurement n.measurement Option.isSome v = fail₂ v m n := by
  rw [Enlarge.fail,stopped,stopped]; rfl

/-- The defect squared covers the loss of the fallback part of the dual square. -/
lemma Player.reserve : (1/4:ℝ) • m.T₀ ≤ m.H^2 := by
  have e : m.H*m.T₀*m.H ≤ m.H^2 := by
    have p : m.T₀ ≤ 1 := sub_nonneg.mp m.P_pos
    exact (sandwich_le p m.H_pos.posSemidef.isHermitian.eq).trans_eq (by
      rw [Matrix.mul_one,pow_two])
  rw [Player.H,Matrix.sub_mul,Matrix.one_mul,m.left_action,Matrix.mul_sub,
    Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,m.fallback_action] at e
  refine le_trans (b:=(1/4:ℝ) • m.T₀)
    (smul_le_smul_of_nonneg_right (by norm_num) m.t0_pos) ?_
  refine le_trans (le_of_eq ?_) e
  module

lemma Player.fails_twice : m.failure ≤ (2:ℝ) • m.H := by
  have e := m.reserve
  rw [Player.H,pow_two,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    ← pow_two,m.square] at e
  rw [Player.failure,Player.H,two_smul]
  exact (sub_nonneg.mp (show 0 ≤ (1-m.Z)+(1-m.Z)-(1-m.good) from
    (sub_nonneg.mpr e).trans_eq (by abel)))

/-- A successful measurement on one side pays half the opposite blank event. -/
lemma solo_charge :
    pair v m.good n.failure ≤ 2*badPred v m R := by
  have e := pair_le_r v m.good_pos n.fails_twice
  rw [pair_smul_r] at e
  exact e.trans (mul_le_mul_of_nonneg_left (cross v m n) (by norm_num))

theorem alone :
    Padding.soloCost m.measurement n.measurement Option.isSome v ≤ err₂ v m n := by
  rw [Padding.soloCost,stopped,stopped,
    show 1-m.failure = m.good by rw [Player.failure,sub_sub_cancel],
    show 1-n.failure = n.good by rw [Player.failure,sub_sub_cancel]]
  have a := solo_charge m n v
  have b := solo_charge n m (reverse v)
  rw [flip_pair] at b
  unfold err₂
  linarith only [a,b]

end MIPStar.GapFormal.HalfGap.Grove
end

/-! Firth's two projected norms, without dividing by the norm of the test vector. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Firth
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {Z X ι κ : Type} [Fintype Z] [Fintype X] [Fintype ι] [Fintype κ]

/-- Real Hilbert pairings of the two rectangular stack maps. -/
structure Contraction (ι κ : Type) [Fintype ι] [Fintype κ] where
  run : (ι → ℂ) → κ → ℂ
  back : (κ → ℂ) → ι → ℂ
  adj : ∀ y x, RI y (run x) = RI (back y) x
  sub : ∀ y z, back (y-z) = back y-back z
  cost : ∀ x, N₂ (run x) ≤ N₂ x

lemma Contraction.dual (D : Contraction ι κ) (y : κ → ℂ) :
    N₂ (D.back y) ≤ N₂ y := by
  have h := (cauchy y (D.run (D.back y))).trans
    (mul_le_mul_of_nonneg_left (D.cost _) (sq_nonnegative _))
  rw [D.adj,ip_self,pow_two] at h
  by_cases e : 0 < N₂ (D.back y)
  · exact le_of_mul_le_mul_right h e
  exact (le_of_not_gt e).trans (sq_nonnegative y)

lemma bound (v w : ι → ℂ) : RI v w ≤ √(N₂ v)*√(N₂ w) := by
  rw [← sqrt_mul (sq_nonnegative _)]
  exact le_sqrt_of_sq_le (cauchy _ _)

lemma paired (p : Draw Z) (v w : Z → ι → ℂ) :
    p.E (fun z => RI (v z) (w z)) ≤
      √(p.E fun z => N₂ (v z))*√(p.E fun z => N₂ (w z)) :=
  p.cs (fun _ => sq_nonnegative _) (fun _ => sq_nonnegative _) (fun _ => bound _ _)

def together (p : Draw Z) (k : Z → Draw X) (f : Z → X → ℝ) :=
  p.E fun z => (k z).E (f z)

lemma combined (p : Draw Z) (k : Z → Draw X) (v w : Z → X → ι → ℂ) :
    together p k (fun z x => RI (v z x) (w z x)) ≤
      √(together p k fun z x => N₂ (v z x))*√(together p k fun z x => N₂ (w z x)) :=
  p.cs (fun _ => Draw.nn _ fun _ => sq_nonnegative _)
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => paired _ _ _)

def residual (p : Draw Z) (M : Z → κ → ℂ) (z : Z) := M z-p.mean M
variable (p : Draw Z) (k : Z → Draw X)
  (D : Contraction ι κ) (T : Z → X → Contraction ι κ)
  (M : Z → κ → ℂ) (U : X → ι → ℂ) (u : ι → ℂ)
local notation "b₀" => p.mean M
local notation "r₀" => residual p M
local notation "P₀" => together p k

def tested := p.E (fun z => N₂ (M z))

def normY := N₂ (b₀) - N₂ (D.back (b₀))

def normX := tested p M - normY p D M

lemma normY_nn : 0 ≤ normY p D M := sub_nonneg.mpr (D.dual _)

lemma price_residual : p.E (fun z => N₂ (r₀ z)) ≤ normX p D M := by
  change p.spread M (b₀) ≤ _
  rw [Draw.spread_eq,ip_self,normX,normY,tested]
  linarith only [sq_nonnegative (D.back (b₀))]

lemma normX_nn : 0 ≤ normX p D M :=
  (p.nn fun _ => sq_nonnegative _).trans (price_residual p D M)

lemma price_back : p.E (fun z => N₂ (D.back (M z))) ≤ normX p D M := by
  have g := p.mono fun z => D.dual (r₀ z)
  have e : p.E (fun z => RI (D.back (M z)) (D.back (b₀))) = N₂ (D.back (b₀)) := by
    simp only [← D.adj,← Draw.ip_mean]
    rw [D.adj,ip_self]
  simp only [residual,D.sub,sq_sub,p.sub,p.add,p.const,p.scale,e,← Draw.ip_mean,
    ip_self] at g
  unfold normX tested normY
  linarith only [g]

/-- Complementary slackness in pairing form. -/
def Centered : Prop := ∀ y x, (P₀ fun z w => RI y ((T z w).run x)) = RI y (D.run x)

def difference (y : κ → ℂ) (z : Z) (w : X) := D.back y-(T z w).back y
variable (h : Centered p k D T)
include h

lemma zero (y : κ → ℂ) (x : ι → ℂ) :
    (P₀ fun z w => RI (difference D T y z w) x) = 0 := by
  have e := h y x
  unfold together at e ⊢
  simp only [difference,ip_sub_l,← Contraction.adj,Draw.sub,Draw.const,e,sub_self]

lemma price_difference :
    (P₀ fun z w => N₂ (difference D T (b₀) z w)) ≤ normY p D M := by
  have e := h (b₀) (D.back (b₀))
  have g := p.mono (fun z => (k z).mono fun w => (T z w).dual (b₀))
  unfold together at e ⊢
  simp only [Contraction.adj,ip_self] at e
  simp only [Draw.const] at g
  have f (z w) : N₂ (difference D T (b₀) z w) =
      N₂ ((T z w).back (b₀)) + N₂ (D.back (b₀)) -
      2*RI ((T z w).back (b₀)) (D.back (b₀)) := by
    rw [difference,ScalePrice.Stack.flip_sub,sq_sub]
  simp only [f,Draw.sub,Draw.add,Draw.scale,Draw.const,e]
  unfold normY
  linarith only [g]

end MIPStar.GapFormal.HalfGap.Firth
end

/-! Factor a column of square matrices into a contraction and its adjoint. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Firth
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {Z X ι κ : Type} [Fintype Z] [Fintype X] [Fintype ι] [Fintype κ]

def join (a : X → ι → ℂ) (z : X × ι) := a z.1 z.2

def part (v : X × ι → ℂ) (a : X) (j : ι) := v (a,j)

lemma spread_join (v : X × ι → ℂ) (a : X → ι → ℂ) :
    RI v (join a) = ∑ i, RI (part v i) (a i) := by
  simp only [BridgeWalsh.ip,dotProduct,Fintype.sum_prod_type,Pi.star_apply,join,
    Complex.re_sum,part]

lemma join_sq (a : X → ι → ℂ) : N₂ (join a) = ∑ i, N₂ (a i) := by
  rw [← ip_self,spread_join]
  rfl

lemma join_sub (a b : X → ι → ℂ) :
    join a-join b = join (fun i => a i-b i) := rfl

omit [Fintype ι] [Fintype X] in
lemma join_mean (p : Draw Z) (a : X → Z → ι → ℂ) :
    p.mean (fun z => join (fun i => a i z)) = join (fun i => p.mean (a i)) := by
  funext j
  simp only [Draw.mean,join,Finset.sum_apply,Pi.smul_apply]

lemma join_var (p : Draw Z) (a : X → Z → ι → ℂ) :
    Moving.var p (fun z => join (fun i => a i z)) = ∑ i, Moving.var p (a i) := by
  simp only [Moving.var,join_mean,join_sq,Draw.sum,sum_sub_distrib]

def assembly (A : X → Op ι)
    (e : ∀ u : ι → ℂ, (∑ i, N₂ (A i *ᵥ u)) ≤ N₂ u) : Contraction ι (X × ι) where
  run u := join fun i => A i *ᵥ u
  back y := ∑ i, (A i)ᴴ *ᵥ part y i
  sub y z := by
    have a (i) : part (y-z) i = part y i-part z i := rfl
    simp only [a,Matrix.mulVec_sub,sum_sub_distrib]
  adj y u := by
    rw [spread_join,ip_sym _ u,ip_sum_r]
    exact sum_congr rfl fun i _ => (ip_adj' _ _ _).trans (ip_sym _ _)
  cost u := by rw [join_sq]; exact e u

end MIPStar.GapFormal.HalfGap.Firth
end
