import Connes.HalfGap.Base
import Connes.HalfGap.Game.Abstention
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Charge
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Crossing
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope190
import Connes.HalfGap.Lemmas.Slope410
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantD
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Stage estimate at a visible prefix with the full transcript on either side. -/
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
variable (f : PrefixBudget price k T) (size : Fintype.card F = 2^18)
  (good : Boundary.Good e.π) (list : HS.Collision (Draw.uniform Index) e.hash χ)
  (hs : Signal.Separate S)
include f size good list hs

theorem hiddenL (i : Pair (Addr W)) (j : Fin 16) (u : Path F) :
    StageBound T ((data F).E fun z => feeL S k i (join j u z) j)
      ((data F).E fun z => (routeL S Q b i (join j u z)).bad j.castSucc)
      ((data F).E fun z => (routeL S Q b i (join j u z)).turn j) := by
  refine ⟨Draw.nn _ (fun z => localBill_nn _ _ _ _ f.pos.le),
    Draw.nn _ (fun z => Route.bad_nn ..),?_⟩
  let x := fun z => full i (join j u z)
  let y := short i j (past j u)
  let read : Reply F → Report F := fun a => a.2.2.2
  let tell := fun z => e.triple i (join j u z) j
  have w := HS.Fine.estimate
    (HS.flipped (HS.coarse (S.Q y).toProjectors read))
    e.total (e.incoming j) (e.outgoing j) b.ok
    (b.reports i j (past j u)) (HS.flipped (Q (front i)))
    (fun z => (S.P (x z)).toProjectors) tell
    (fun z => (HS.rect (S.u (x z)))) (HS.rect (S.v y))
    f.nn (fun z => feeL S k i (join j u z) j)
    (e.previous_collision j good) (e.next_collision j size good) list (by
      intro z
      simp only [HS.report_eq,feeL,prev,past_join]
      let get := fun a => e.whole j z (read a)
      exact HalfGap.full_left S (x z) y f (tell z) get hs
        (fun a c v => e.from_prefix j u z i a c v))
  simpa only [routeL,Route.measured,true_left,true_right,tell,triple,x] using w

theorem hiddenR (i : Pair (Addr W)) (j : Fin 16) (u : Path F) :
    StageBound T ((data F).E fun z => feeR S k i (join j u z) j)
      ((data F).E fun z => (routeR S P b i (join j u z)).bad j.castSucc)
      ((data F).E fun z => (routeR S P b i (join j u z)).turn j) := by
  refine ⟨Draw.nn _ (fun z => localBill_nn _ _ _ _ f.pos.le),
    Draw.nn _ (fun z => Route.bad_nn ..),?_⟩
  let x := fun z => full i (join j u z)
  let y := short i j (past j u)
  let read : Reply F → Report F := fun a => a.2.2.2
  let tell := fun z => e.triple i (join j u z) j
  have w := HS.Fine.estimate
    (HS.flipped (HS.coarse (S.P y).toProjectors read))
    e.total (e.incoming j) (e.outgoing j) b.ok
    (b.reports i j (past j u)) (HS.flipped (P (front i)))
    (fun z => (S.Q (x z)).toProjectors) tell
    (fun z => (HS.rect (S.v (x z)))ᵀ) (HS.rect (S.u y))ᵀ
    f.nn (fun z => feeR S k i (join j u z) j)
    (e.previous_collision j good) (e.next_collision j size good) list (by
      intro z
      simp only [HS.report_eq,feeR,prev,past_join]
      let get := fun a => e.whole j z (read a)
      exact HalfGap.full_right S y (x z) f get (tell z) hs
        (fun a c v => (e.from_prefix j u z i c a (e.swap v)).symm))
  simpa only [routeR,Route.measured,true_left,true_right,tell,triple,x] using w
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Reverse payments on the actual prompts, including both sides and the C cost. -/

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
variable (f : PrefixBudget price k T) (size : Fintype.card F = 2^18)
  (good : Boundary.Good e.π) (list : HS.Collision (Draw.uniform Index) e.hash χ)
  (hs : Signal.Separate S)
include f size good list hs

theorem paid_stage (j : Fin 16) :
    StageBound T (stage S k j) ((routes S P Q b).bad j.castSucc)
      ((routes S P Q b).turn j) := by
  rw [route_bad,route_turn]
  exact StageBound.half
    (price_law (fun i r => feeL S k i r j)
      (fun i r => (routeL S Q b i r).bad j.castSucc)
      (fun i r => (routeL S Q b i r).turn j) j (hiddenL S Q b f size good list hs · j))
    (price_law (fun i r => feeR S k i r j)
      (fun i r => (routeR S P b i r).bad j.castSucc)
      (fun i r => (routeR S P b i r).turn j) j (hiddenR S P b f size good list hs · j))

theorem reverse_bill {w : Fin 17 → ℝ} {u : ℝ} (p : Route.Table u w) :
    w 0*(routes S P Q b).bad 0 ≤ w (Fin.last 16)*(routes S P Q b).bad (Fin.last 16) +
      (16*(HS.Fine.stageFee T)^2)*(ScalePrice.fair e.menu.C).E (paid S k)/u := by
  have h := paid_stage S P Q b f size good list hs
  rw [← average_stage]
  exact Route.bill p _ (fun j => (h j).xn) (T:=T) (fun j => (h j).price)

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Mean correction, the first comparison and the reverse transcript. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option synthInstance.maxSize 4096
variable {J : Type} {price : J → Penalty} {k T : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open Wire.Protocol

/-- The inspection weights in the unnormalized direct estimate, after division by y. -/
structure Invoice where
  gap : ℝ
  k : ℝ
  ka : ℝ
  kb : ℝ
  p : ℝ
  j : ℝ
  i : ℝ
  a : ℝ
  c : ℝ
  b : ℝ
  independent : ℝ

def invoice (r : Transfer.Rates) (p : Transfer.Price) (q : Schedule) (k : ℝ)
    (f : Schedule) : Invoice where
  gap := r.gap
  k := k
  ka := k*f .left
  kb := k*f .right
  p := p.t*q .common*W.P
  j := p.t*q .common*W.J
  i := p.t*W.I
  a := p.t*q .left*W.A
  c := p.t*q .common*W.C
  b := p.t*q .right*W.B
  independent := p.t*W.ind

/-- Coefficients shared by the two orientations and the three mean terms. -/
structure Column where
  M : ℝ
  j : ℝ
  ω : ℝ
  τ : ℝ
  β : ℝ
  cm : ℝ
  cv : ℝ
  h : ℝ
  μ : ℝ
  t : ℝ
  lam : ℝ
  p : ℝ
  c : ℝ
  u : ℝ
  l : ℝ
  T : ℝ
  B : ℝ
  r : ℝ
  w : Fin 17 → ℝ
  z : ℝ

namespace Column
variable (d : Column)

def alpha := 1+1/d.β

def last := d.w (Fin.last 16)

structure Valid (price : J → Penalty) (i : Invoice) : Prop where
  cross : CrossBudget price i.kb d.B
  prefixPay : PrefixBudget price i.k d.T
  table : Route.Table d.r d.w
  rate : Sector.Rate d.h d.μ d.t d.lam d.p (d.w 0) d.c d.u d.l
  beta : 0 < d.β
  shift : Sector.Shift d.M d.j d.ω (Wire.Protocol.tangent d.τ d.c) d.cm d.cv
  cancel : d.h*d.t = d.ω*rho
  paid : i.gap+d.h^2*d.t^2/(4*d.μ)+d.ω^2/(4*d.cv) ≤ earned d.τ d.c
  mixed : d.cv+(1+d.β)/4/W.u ≤ d.z*(1-W.ν .full)
  full : d.μ ≤ d.z*W.ν .full
  independent : 0.627501*(d.z+i.gap) ≤ i.independent
  worth : 0 ≤ d.z+i.gap
  terminal : 16*(HS.Fine.stageFee d.T)^2/d.r ≤ i.c
  initial : (1/d.p)*d.B ≤ i.b
end Column
end MIPStar.GapFormal.HalfGap
end

/-! Combine the independent, prefix and cross payments. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option synthInstance.maxSize 4096
variable {J : Type} {price : J → Penalty} {k T : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open Wire.Protocol

namespace Column
variable {d : Column} {i : Invoice} (v : d.Valid price i)
include v
local notation "n" => W.ν ScalePrice.Style.full

lemma Valid.motion {F A L D σ : ℝ} (f : 0 ≤ F) (a : W.u*L ≤ A)
    (l : 0 ≤ L) (h : σ = (1-n)*A+n*F) (p : σ ≤ 0.627501*D) (g : 0 ≤ D) :
    d.cv*A+(1+d.β)/4*L+d.μ*F+i.gap*σ ≤ i.independent*D := by
  have hu := W.mixWeights.2.2.2.1
  have hb := v.beta
  have b := mul_le_mul_of_nonneg_left a
    (show 0 ≤ (1+d.β)/4/W.u by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hu.ne'] at b
  have t := mul_le_mul_of_nonneg_right v.mixed ((mul_nonneg hu.le l).trans a)
  have r := mul_le_mul_of_nonneg_right v.full f
  have m := mul_le_mul_of_nonneg_left p v.worth
  have e := mul_le_mul_of_nonneg_right v.independent g
  rw [h] at m ⊢
  linarith only [b,t,r,m,e]

theorem Valid.balance {X F A L D σ U m B C r s k y z w : ℝ}
    (hx : 0 ≤ X) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (e : earned d.τ d.c*X ≤ Wire.Protocol.tangent d.τ d.c*U+k+
      (d.w 0*r+d.μ*F+d.h^2*d.t^2/(4*d.μ)*X+
        d.h*d.t*w+(1/d.p)*(d.B*B)))
    (shift : Wire.Protocol.tangent d.τ d.c*U ≤ d.cm*m+d.cv*A+
      d.ω^2/(4*d.cv)*X-d.ω*(rho*w))
    (colors : k ≤ d.alpha*y+(1+d.β)/4*L)
    (route : d.w 0*r ≤ d.last*s+16*(HS.Fine.stageFee d.T)^2*C/d.r)
    (motion : d.cv*A+(1+d.β)/4*L+d.μ*F+i.gap*σ ≤ i.independent*D)
    (decoder : d.cm*m+d.alpha*y+d.last*s ≤ z) :
    i.gap*(X+σ) ≤ z+i.c*C+i.b*B+i.independent*D := by
  have a := mul_le_mul_of_nonneg_right v.paid hx
  have b := mul_le_mul_of_nonneg_right v.initial hb
  have c := mul_le_mul_of_nonneg_right v.terminal hc
  rw [← div_mul_eq_mul_div] at route
  rw [v.cancel] at e
  linarith only [a,b,c,e,shift,colors,route,motion,decoder]
end Column
end MIPStar.GapFormal.HalfGap
end

/-! Decompose the signed one-coordinate cost by physical tests. -/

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
open ScalePrice.Decoder Connes.Dinur
local notation "D₀" => Draw.uniform (Addr W)
variable (i : Addr W) (ψ : ι × κ → ℂ)
local notation "ξ" => Menu.center S
open Connes.Dinur.BridgeWalsh (ip_smul_r ip_sub_r ip_sym ip_self)
open ScalePrice (fair)
variable (d : HalfGap.Column) (n : Invoice) (C : Addr W → ι × κ → ℂ)

def addressPay :=
  n.p*(fair e.menu.P).E (paid S n.k)+n.j*(fair e.menu.J).E (paid S n.k)+
    n.i*(fair e.menu.I).E (fun z => S.D z.1 z.2)+n.a*(fair e.menu.A).E (paid S n.ka)

def totalPay :=
  addressPay S n+n.c*(fair e.menu.C).E (paid S n.k)+
    n.b*(fair e.menu.B).E (paid S n.kb)+
    n.independent*e.menu.independent.E (fun z => S.D z.1 z.2)

def solo :=
  (D₀).E (fun i =>
    (marked P b.ok i).alone (marked Q b.ok i) (lineMid S i))/4

def Pays :=
  d.cm*abstained P Q b C+d.alpha*solo S P Q b+
    d.last*(routes S P Q b).bad (Fin.last 16) ≤ addressPay S n

lemma balanced (h : 0 < d.β) :
    skew P Q b ξ ≤ d.alpha*solo S P Q b+(1+d.β)/4*motion S ξ .line :=
  (Report.average ξ (marked P b.ok) (marked Q b.ok) (lineMid S) h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (line_spread S ξ) (by positivity)))

omit [DecidableEq F] in
lemma account {r : Transfer.Rates} {p : Transfer.Price} {k : ℝ} {f : Schedule}
    (hk : p.h = p.t*k) (hf : f .common = 1) :
    totalPay S (invoice r p q k f) =
      p.h*e.menu.activeLoss (q*f) (Signal.loss S)+
      p.t*e.menu.integrate q (fun z => S.D z.1 z.2) := by
  rw [Menu.activeLoss_eq,Menu.expand]
  unfold totalPay addressPay paid
  simp only [localBill,invoice,Pi.mul_apply,hf,hk,Draw.add,Draw.scale]
  ring
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Reduce the unnormalized direct estimate to a single decoder inequality. -/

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
open ScalePrice.Decoder Connes.Dinur
local notation "D₀" => Draw.uniform (Addr W)
variable (i : Addr W) (ψ : ι × κ → ℂ)
local notation "ξ" => Menu.center S
open Connes.Dinur.BridgeWalsh (ip_smul_r ip_sub_r ip_sym ip_self)
open ScalePrice (fair)
variable (d : HalfGap.Column) (n : Invoice) (C : Addr W → ι × κ → ℂ)

theorem summed (v : d.Valid price n) (hs : Signal.Separate S)
    (size : Fintype.card F = 2^18) (good : Boundary.Good e.π)
    (list : HS.Collision (Draw.uniform Index) e.hash χ)
    (test : Scored b) (m : displaced S C d.M) (a : Pays S P Q b d n C) :
    n.gap*(N₂ ξ+Menu.spread S) ≤ totalPay S n := by
  have payB : 0 ≤ (fair e.menu.B).E (paid S n.kb) :=
    Draw.nn _ fun z => localBill_nn _ S z.1 z.2 v.cross.pos.le
  have payC : 0 ≤ (fair e.menu.C).E (paid S n.k) :=
    Draw.nn _ fun z => localBill_nn _ S z.1 z.2 v.prefixPay.pos.le
  have credit := v.motion (motion_pos S ξ .full) (part_line S ξ)
    (motion_pos S ξ .line) (native_spread S) (separation S v.cross.toBasics)
    (Draw.nn _ fun z => S.nonneg z.1 z.2)
  exact v.balance (sq_nonnegative ξ) payB payC (score S P Q b ξ v.rate v.cross test d.τ)
    (shift_average S P Q b v.shift C m) (balanced S P Q b d v.beta)
    (reverse_bill S P Q b v.prefixPay size good list hs v.table) credit a

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end
