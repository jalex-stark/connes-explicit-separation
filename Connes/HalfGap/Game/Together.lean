import Connes.HalfGap.Base
import Connes.HalfGap.Game.Abstention
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Compared
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Crossing
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff
import Connes.HalfGap.Game.TwoImages
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.WideCoarse

/-! Sum the local bills over addresses and split off the full-question charge. -/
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
local notation "D₀" => Draw.uniform (Addr W)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}

omit [Nonempty W] [DecidableEq F] in
lemma pilot_swap (i : Addr W) (f : Prompt (Addr W) F × Prompt (Addr W) F → ℝ) :
    (e.localTests i).I.E (fun z => f z.swap) = (e.localTests i).I.E f := by
  unfold ScalePrice.LocalTests.I
  rw [Draw.product_E,Draw.product_E]
  exact Draw.flip _ _ _

def fullBill (n : Invoice) := (fair e.menu.A).E (paid S n.ka)

lemma break_payment (n : Invoice) :
    addressPay S n = (D₀).E (fun i => payment S i n)+n.a*fullBill S n := by
  have h (f : Prompt (Addr W) F × Prompt (Addr W) F → ℝ) :
      (fair e.menu.P).E f = (D₀).E fun i => (e.localTests i).P.E f := by
    rw [fair_E]
    simp only [menu,Draw.bind_E,primary_swap]
    ring
  have t (f : Prompt (Addr W) F × Prompt (Addr W) F → ℝ) :
      (fair e.menu.I).E f = (D₀).E fun i => (e.localTests i).I.E f := by
    rw [fair_E]
    simp only [menu,Draw.bind_E,pilot_swap]
    ring
  rw [addressPay,h,t]
  simp only [payment,fullBill,paidP,paidJ,paidI,fair_E,menu,Draw.bind_E,
    div_eq_mul_inv,Draw.add,Draw.scale,Draw.scale']
variable {S} {G : ℝ} {C : Addr W → ι × κ → ℂ}
  (h : ∀ i, Selected S i d n r G (C i))
include h
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Projected A price with the full question on the left. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
variable {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : K → Penalty} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}
variable (x : X) (y : Y) (J : Op (ι × κ))
local notation "Zxy" => S.z x y
local notation "Pv" => Lens.cut (S.P x) ⊗ₖ (1 : Op κ)
local notation "Qv" => (1 : Op ι) ⊗ₖ Lens.cut (S.Q y)
variable {S x y J} (h : Checks S x y J false)
include h

theorem Checks.back {a δ T k : ℝ} (ha : 0 ≤ a) (hd : 1 < δ) (det : 0 < δ*(δ-1)-a^2)
    (pay : Funds price a δ T) (fee : 1+δ/(δ*(δ-1)-a^2) ≤ T*k) :
    N₂ (Pv *ᵥ (J *ᵥ S.v y))+a*N₂ (Pv *ᵥ (S.v y-S.u x)) ≤ T*localBill k S x y := by
  have w := h.proj
  have h' : Test false Qv Pv J := ⟨w.right,w.left,w.both.symm,w.cut,w.qc,w.pc,by simp⟩
  have hz : (Qv*Pv) *ᵥ Zxy = Zxy := by
    rw [← w.both]
    exact Checks.exposed (S:=S) (x:=x) (y:=y)
  have e := h'.shield_point hz (S.fix_v y) (S.fix_u x) ha hd det
  have g : a*change S x y+δ*subcost S x y ≤ T*S.D x y :=
    pay.use (S.cost x y) (change_nn S x y)
  unfold subcost at g
  rw [← product_eq S (Draw.uniform X) (Draw.uniform Y)] at g
  have f := mul_le_mul fee h.loss (sq_nonnegative _)
    ((show 0 ≤ 1+δ/(δ*(δ-1)-a^2) by have hd' := zero_lt_one.trans hd; positivity).trans fee)
  unfold localBill
  dsimp only at e
  rw [← w.both] at e
  unfold change Moving.joint left right at g
  linarith only [e,g,f]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! The last comparison can be paid for each fixed ordered pair and game mode. -/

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
local notation "D₀" => Draw.uniform (Addr W)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open ScalePrice.Decoder
variable (i : Pair (Addr W)) (d : HalfGap.Column) (n : Invoice)

def ask (i : Pair (Addr W)) (z : Packet F) (t : F) (w : Line F) :=
  (line (front i) w,full i z)

def observe (e : Protocol (Addr W) F) (f : Packet F → F → Line F → ℝ) :=
  (data F).E fun z => (Draw.uniform F).E fun t =>
    (e.lines (pointAt z.1 t)).E fun w => f z t w

def paidA (k : ℝ) := e.observe fun z t w =>
  (paid S k (ask i z t w)+paid S k (ask i z t w).swap)/2

def lastMiss :=
  (data F).E fun z =>
    ((routeL S Q b i z).bad (Fin.last 16)+(routeR S P b i z).bad (Fin.last 16))/2

def singles (j : Addr W) :=
  (marked P b.ok j).alone (marked Q b.ok j) (lineMid S j)/4

def LocalPay (C : ι × κ → ℂ) :=
  d.cm*blank P Q b (front i) C+d.alpha*singles S P Q b (front i)+d.last*lastMiss S P Q b i ≤
    payment S (front i) n+n.a*paidA S i n.ka

omit [DecidableEq F] in
lemma paidA_nn (h : 0 ≤ k) : 0 ≤ paidA S i k :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => Draw.nn _ fun _ => div_nonneg
    (add_nonneg (localBill_nn _ S _ _ h) (localBill_nn _ S _ _ h)) (by norm_num)

lemma last_average :
    (sample W).E (fun j => lastMiss S P Q b j) = (routes S P Q b).bad (Fin.last 16) := by
  rw [route_bad]
  simp only [lastMiss,tape,Draw.product_E,div_eq_mul_inv,Draw.add,Draw.scale']

omit [DecidableEq F] in
lemma full_average : (sample W).E (fun j => paidA S j n.ka) = fullBill S n := by
  simp only [fullBill,paidA,observe,fair_E,menu,primary,Draw.map_E,Draw.product_E,Draw.bind_E,
    div_eq_mul_inv,Draw.add,Draw.scale',tape,ask]

theorem all_paid (C : Addr W → ι × κ → ℂ)
    (h : ∀ j, LocalPay S P Q b j d n (C (front j))) :
    Pays S P Q b d n C := by
  unfold LocalPay at h
  have f := (sample W).mono h
  rw [Draw.add,Draw.add,Draw.scale,Draw.scale,Draw.scale,
    sample_front (fun j => blank P Q b j (C j)),sample_front (singles S P Q b),
    last_average,Draw.add,sample_front (fun j => payment S j n),Draw.scale,full_average] at f
  rw [Pays,break_payment]
  unfold singles at f
  simpa only [abstained,solo,div_eq_mul_inv,Draw.scale'] using f
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Pay the comparison and the change of vector only on the image of the full prompt. -/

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
local notation "D₀" => Draw.uniform (Addr W)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open ScalePrice.DrawCost
variable (i : Pair (Addr W))
local notation "Xw" => line (front i)

def cutR (z : Packet F) := (1 : Op ι) ⊗ₖ Lens.cut (S.Q (full i z))

def cutL (z : Packet F) := Lens.cut (S.P (full i z)) ⊗ₖ (1 : Op κ)

def caughtR := e.observe fun z t w =>
  N₂ (cutR S i z *ᵥ (aMiss S i z t w *ᵥ S.u (Xw w)))

def caughtL := e.observe fun z t w =>
  N₂ (cutL S i z *ᵥ (aBack S i z t w *ᵥ S.v (Xw w)))

def moveR := e.observe fun z _ w =>
  N₂ (cutR S i z *ᵥ (S.u (Xw w)-S.v (full i z)))

def moveL := e.observe fun z _ w =>
  N₂ (cutL S i z *ᵥ (S.v (Xw w)-S.u (full i z)))

def caught := (caughtR S i+caughtL S i)/2

def traveled := (moveR S i+moveL S i)/2
variable {S}

theorem guard_payment (v : r.Valid d n price) (g : Neutral S e.silent e.silent) :
    caught S i+r.a*traveled S i ≤ r.A*paidA S i n.ka := by
  have h := (data F).mono fun z => (Draw.uniform F).mono fun t =>
    on_support (e.lines (pointAt z.1 t)) fun w hw => add_le_add
      ((a_checks g i z t hw).1.shield v.a.le v.tilt v.det v.shield v.paid)
      ((a_checks g i z t hw).2.back v.a.le v.tilt v.det v.shield v.paid)
  simp only [caught,caughtR,caughtL,traveled,moveR,moveL,cutL,cutR,observe,paidA,
    paid,ask,Prod.swap_prod_mk,div_eq_mul_inv,Draw.add,Draw.scale,Draw.scale'] at h ⊢
  linarith only [h]

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Four charges and the balance term in the last price. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Settlement
open Signal Image Moving Connes.Dinur Real W
open Wire.Protocol
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500
variable {J : Type} {price : J → Penalty}
  {d : HalfGap.Column} {n : Invoice} {r : Exterior.Rates}
variable {f : Form} (b : f.Valid d n r) (v : r.Valid d n price)
  {X Y L D E : ℝ}
include b

lemma Form.Valid.point_nonneg : 0 ≤ f.point :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos b.lam b.upos).le

lemma Form.Valid.mixed_nonneg : 0 ≤ f.mixed :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos b.vpos b.upos).le

lemma Form.Valid.ray (x : ℝ) :
    (x*f.γ*f.c*Y)^2 = (f.weight*f.u*x^2)*(f.point*Y^2) ∧
    (x*f.γ*(1+f.G+f.a)*X)^2 = (f.v*f.u*x^2)*(f.mixed*X^2) := by
  have hu := b.upos
  have hl := b.lam
  have hv := b.vpos
  unfold Form.point Form.mixed
  constructor <;> field_simp

lemma Form.Valid.solo {Z : ℝ} (ha : 0 ≤ d.alpha)
    (hs : Z ≤ (f.c*Y+f.a*X)^2) :
    d.alpha*Z+f.point*Y^2+f.mixed*X^2 ≤ r.cp*Y^2+r.ce*X^2 := by
  have a := mul_le_mul_of_nonneg_left (hs.trans (Wake.young _ _ b.nu)) ha
  have c := mul_le_mul_of_nonneg_right b.quoteP (sq_nonneg Y)
  have e := mul_le_mul_of_nonneg_right b.quoteD (sq_nonneg X)
  linarith only [a,c,e]

lemma Form.Valid.line {m Δ : ℝ} (x y : ℝ) (hc : m^2+r.b*Δ^2/2 ≤ D)
    (hd : 0 < r.b) :
    (2*root*x*m+root*(y+f.g*x)*Δ)^2 ≤
      (f.u*x^2+f.l*(y+f.g*x)^2)*(r.cx*D) := by
  apply Firth.linePrice hd root_pos b.fixed
  refine hc.trans_eq ?_
  have hu := b.upos
  have hs := gap
  rw [b.stack,root_sq]
  field_simp
  ring
include v

lemma Form.Valid.full {m Δ : ℝ} (x : ℝ) (he : 0 ≤ E)
    (hc : m^2+r.a*Δ^2 ≤ r.A*E) :
    (m+x*Δ)^2 ≤ (f.R+f.t r*x^2)*(n.a*E) := by
  apply Firth.aPrice v.a
  · rw [Form.t,div_mul_cancel₀ _ v.a.ne']
  · rw [← mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_right b.booked he)

omit v in
lemma Form.Valid.multiply {U C : ℝ} (hc : 0 ≤ C)
    (he : (1-h)*U ≤ (f.R+f.z)*C) : d.last*U ≤ C := by
  have a := mul_le_mul_of_nonneg_left he b.positive
  apply le_of_mul_le_mul_left _ survival
  linarith only [a,mul_le_mul_of_nonneg_right b.last hc]
end MIPStar.GapFormal.HalfGap.Settlement
end

/-! Pay for the two angle components using the same positive form. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Settlement
open Signal Image Moving Connes.Dinur Real W
open Wire.Protocol
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500
variable {J : Type} {price : J → Penalty}
  {d : HalfGap.Column} {n : Invoice} {r : Exterior.Rates}
variable {f : Form} (b : f.Valid d n r) (v : r.Valid d n price)
  {X Y L D E : ℝ}
variable {U A B p Δ Z M x y : ℝ}
include b v

/-- Comparison after weighting the two components of the dual test vector. -/
theorem Form.Valid.pay (ha : 0 ≤ d.alpha)
    (he : 0 ≤ E) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (hs : Z ≤ (f.c*Y+f.a*X)^2) (hu : (1-h)*U ≤ M^2)
    (hc : A^2+r.a*B^2 ≤ r.A*E) (hg : p^2+r.b*Δ^2/2 ≤ D)
    (cycle : x^2+y^2=1)
    (cost : M ≤ A+x*B+(2*root*x*p+root*(y+f.g*x)*Δ)+x*f.γ*f.c*Y+
      x*f.γ*(1+f.G+f.a)*X) :
    d.alpha*Z+d.last*U ≤ r.ce*X^2+r.cp*Y^2+r.cx*D+n.a*E := by
  have j := Firth.onCircle (r:=f.R) cycle (sub_nonneg.mpr b.upper) b.lower b.det
  have h₀ := b.Rpos
  have h₁ := b.upos
  have h₂ := b.lpos
  have h₃ := b.lam
  have h₄ := b.vpos
  have h₅ := v.paypos
  have h₆ := v.cx
  have ht : 0 ≤ f.t r := (div_pos h₀ v.a).le
  have hp := b.point_nonneg
  have hf := b.mixed_nonneg
  have h₇ := b.ray (Y:=Y) (X:=X) x
  have h₈ := Firth.pay (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (b.full v x he hc) (b.line x y hg v.b) h₇.1.le h₇.2.le hm cost j
  have h₉ := b.multiply (by positivity) (hu.trans h₈)
  linarith only [h₉,b.solo ha hs]

omit b v in
lemma circle {u m g : ℝ} (hu : 0 ≤ u)
    (hm : m^2+g^2 = u^2) (hn : 0 ≤ m) (hg : 0 ≤ g) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^2+y^2=1 ∧ m=x*u ∧ g=y*u := by
  by_cases he : u = 0
  · refine ⟨1,0,by norm_num,le_rfl,by norm_num,?_,?_⟩ <;>
      rw [he] at hm ⊢ <;> nlinarith only [hm,sq_nonneg m,sq_nonneg g]
  refine ⟨m/u,g/u,div_nonneg hn hu,div_nonneg hg hu,?_,
    (div_mul_cancel₀ _ he).symm,(div_mul_cancel₀ _ he).symm⟩
  rw [div_pow,div_pow,← add_div,hm,div_self (pow_ne_zero _ he)]
end MIPStar.GapFormal.HalfGap.Settlement
end

/-! Average the dual test before extracting the two angle coordinates. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Settlement
open Signal Image Moving Connes.Dinur Real W
open Wire.Protocol
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500
variable {J : Type} {price : J → Penalty}
  {d : HalfGap.Column} {n : Invoice} {r : Exterior.Rates}

/-- All entries are squared norms on one orientation, before averaging. -/
structure Side where
  finalLoss : ℝ
  tested : ℝ
  primary : ℝ
  caught : ℝ
  moved : ℝ
  variance : ℝ
  spread : ℝ
  failure : ℝ
  wrong : ℝ

namespace Side
variable (s : Side)

/-- The two projected norms in Firth are used without normalizing the witness.
The square of its norm equals the sum of the two weights. -/
def due (x y : ℝ) :=
  √s.tested*√s.caught+√x*√s.moved+√y*√s.variance+
  √s₀*(√x*√s.variance)+2*root*(√x*√s.primary)+
  √(h/(1-s₀))*(√x*√s.spread+√x*√s.failure+√x*√s.wrong)

structure Good : Prop where
  tested : 0 ≤ s.tested
  primary : 0 ≤ s.primary
  caught : 0 ≤ s.caught
  moved : 0 ≤ s.moved
  variance : 0 ≤ s.variance
  spread : 0 ≤ s.spread
  failure : 0 ≤ s.failure
  wrong : 0 ≤ s.wrong
  detect : (1-h)*s.finalLoss ≤ s.tested
  witness : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y=s.tested ∧ s.tested ≤ s.due x y
variable {Z : Type} [Fintype Z] (p : Draw Z) (f : Z → Side)

def mean : Side where
  finalLoss := p.E (fun z => (f z).finalLoss)
  tested := p.E (fun z => (f z).tested)
  primary := p.E (fun z => (f z).primary)
  caught := p.E (fun z => (f z).caught)
  moved := p.E (fun z => (f z).moved)
  variance := p.E (fun z => (f z).variance)
  spread := p.E (fun z => (f z).spread)
  failure := p.E (fun z => (f z).failure)
  wrong := p.E (fun z => (f z).wrong)
variable {s} (g : ∀ z, (f z).Good)

lemma pair {x y : Z → ℝ} (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) :
    p.E (fun z => √(x z)*√(y z)) ≤ √(p.E x)*√(p.E y) :=
  p.cs hx hy (fun _ => le_rfl)
include g

theorem aggregate : (mean p f).Good := by
  refine ⟨p.nn (fun z => (g z).tested),p.nn (fun z => (g z).primary),
    p.nn (fun z => (g z).caught),p.nn (fun z => (g z).moved),
    p.nn (fun z => (g z).variance),p.nn (fun z => (g z).spread),
    p.nn (fun z => (g z).failure),p.nn (fun z => (g z).wrong),?_,?_⟩
  · have e := p.mono fun z => (g z).detect
    rw [p.scale] at e
    exact e
  choose x y hx hy eq hm using fun z => (g z).witness
  refine ⟨p.E x,p.E y,p.nn hx,p.nn hy,?_,(p.mono hm).trans ?_⟩
  · rw [← p.add]
    exact p.cong eq
  simp only [due,mean,p.add,p.scale]
  have s := root_pos
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (pair p (fun z => (g z).tested) (fun z => (g z).caught))
    (pair p hx (fun z => (g z).moved))) (pair p hy (fun z => (g z).variance)))
    (mul_le_mul_of_nonneg_left (pair p hx (fun z => (g z).variance)) (sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left (pair p hx (fun z => (g z).primary)) (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (pair p hx (fun z => (g z).spread))
      (pair p hx (fun z => (g z).failure))) (pair p hx (fun z => (g z).wrong))) (sqrt_nonneg _))
end Side
end MIPStar.GapFormal.HalfGap.Settlement
end

/-! Extract the angle and apply the price. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Settlement
open Signal Image Moving Connes.Dinur Real W
open Wire.Protocol
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500
variable {J : Type} {price : J → Penalty}
  {d : HalfGap.Column} {n : Invoice} {r : Exterior.Rates}

namespace Side
variable {s : Side} (g : s.Good) {x y : ℝ}

def bill (s : Side) (x y : ℝ) :=
  √s.caught+x*√s.moved+y*√s.variance+√s₀*(x*√s.variance)+2*root*(x*√s.primary)+
    √(h/(1-s₀))*(x*√s.spread+x*√s.failure+x*√s.wrong)
include g

lemma axes : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^2+y^2=1 ∧ √s.tested ≤ s.bill x y := by
  obtain ⟨u,v,hu,hv,hc,hb⟩ := g.witness
  obtain ⟨x,y,hx,hy,he,hm,hn⟩ := circle (sqrt_nonneg s.tested)
    (by rw [sq_sqrt hu,sq_sqrt hv,sq_sqrt g.tested,hc])
    (sqrt_nonneg u) (sqrt_nonneg v)
  refine ⟨x,y,hx,hy,he,?_⟩
  by_cases ht : 0 < s.tested
  · apply le_of_mul_le_mul_left _ (sqrt_pos.mpr ht)
    rw [mul_self_sqrt g.tested]
    refine hb.trans_eq ?_
    unfold due bill
    rw [hm,hn]
    ring
  · rw [le_antisymm (le_of_not_gt ht) g.tested,sqrt_zero]
    unfold bill
    have e := root_pos
    positivity
variable {f : Form} (a : f.Valid d n r)
  {X Y Δ : ℝ}
include a

omit g in
lemma ceiling (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : √s.variance ≤ root*Δ) (hw : √s.spread ≤ root*Δ)
    (hf : √s.failure ≤ (1+f.G)*X) (hl : √s.wrong ≤ f.c*Y+f.a*X) :
    s.bill x y ≤ √s.caught+x*√s.moved+
      (2*root*x*√s.primary+root*(y+f.g*x)*Δ)+x*f.γ*f.c*Y+x*f.γ*(1+f.G+f.a)*X := by
  have hs : √s₀ ≤ f.s := sqrt_le_iff.mpr ⟨a.spos,a.smin⟩
  have hm : √(h/(1-s₀)) ≤ f.γ :=
    sqrt_le_iff.mpr ⟨a.gamma,(div_le_iff₀ gap).mpr a.gmin⟩
  have e₁ := mul_le_mul_of_nonneg_left hv hy
  have e₂ := mul_le_mul hs (mul_le_mul_of_nonneg_left hv hx) (by positivity) a.spos
  have e₃ := mul_le_mul hm (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hw hx) (mul_le_mul_of_nonneg_left hf hx))
    (mul_le_mul_of_nonneg_left hl hx)) (by positivity) a.gamma
  unfold bill Form.g
  linarith only [e₁,e₂,e₃]

theorem rated (v : r.Valid d n price) {D E Z : ℝ}
    (ha : 0 ≤ d.alpha) (he : 0 ≤ E) (hd : 0 ≤ D) (hs : Z ≤ (f.c*Y+f.a*X)^2)
    (hA : s.caught+r.a*s.moved ≤ r.A*E) (hp : s.primary+r.b*Δ^2/2 ≤ D)
    (hv : √s.variance ≤ root*Δ) (hw : √s.spread ≤ root*Δ)
    (hf : √s.failure ≤ (1+f.G)*X) (hl : √s.wrong ≤ f.c*Y+f.a*X) :
    d.alpha*Z+d.last*s.finalLoss ≤ r.ce*X^2+r.cp*Y^2+r.cx*D+n.a*E := by
  obtain ⟨x,y,hx,hy,eq,h⟩ := axes g
  refine a.pay v ha he hd (sqrt_nonneg _) hs ?_ ?_ ?_ eq
    (h.trans (ceiling a hx hy hv hw hf hl))
  · rw [sq_sqrt g.tested]; exact g.detect
  · rwa [sq_sqrt g.caught,sq_sqrt g.moved]
  · rwa [sq_sqrt g.primary]

end Side
end MIPStar.GapFormal.HalfGap.Settlement
end
