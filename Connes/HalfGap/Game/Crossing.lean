import Connes.HalfGap.Base
import Connes.HalfGap.Game.Abstention
import Connes.HalfGap.Game.Arrange
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Corner
import Connes.HalfGap.Game.CurveMinors
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.LoomSite
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Exchange the two endpoints and their independent full packets together. -/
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
open ScalePrice (fair fair_E)

abbrev CrossInput (W F : Type) := Pair (Addr W) × Packet F × Packet F

def crossing (W F : Type) [Fintype W] [Nonempty W] [Fintype F] [Nonempty F] :
    Draw (CrossInput W F) :=
  (sample W).product ((data F).product (data F))

omit [DecidableEq F] in
lemma crossing_one (f : Pair (Addr W) → ℝ) :
    (crossing W F).E (fun z => f z.1) = (sample W).E f := by
  simp only [crossing,Draw.product_E,Draw.const]

omit [DecidableEq F] in
lemma crossing_split (f g : Pair (Addr W) × Packet F → ℝ) :
    (crossing W F).E (fun z => (g (z.1,z.2.1)+f (back z.1,z.2.2))/2) =
      ((tape W F).E f+(tape W F).E g)/2 := by
  simp only [crossing,tape,div_eq_mul_inv,Draw.product_E,Draw.scale',Draw.add,Draw.const]
  rw [sample_back (fun i => (data F).E (fun z => f (i,z))),add_comm]

omit [DecidableEq F] in
lemma crossing_swap (f : CrossInput W F → ℝ) :
    (crossing W F).E (fun z => f (back z.1,z.2.2,z.2.1)) = (crossing W F).E f := by
  simp only [crossing,Draw.product_E]
  rw [sample_back (fun i => (data F).E fun s => (data F).E fun t => f (i,t,s))]
  exact (sample W).cong fun i => Draw.flip _ _ (fun s t => f (i,t,s))

lemma crossing_bill (f : Prompt (Addr W) F × Prompt (Addr W) F → ℝ) :
    (crossing W F).E (fun z => f (full (back z.1) z.2.2,full z.1 z.2.1)) =
      (fair e.menu.B).E f := by
  rw [fair_E]
  let g := fun z : CrossInput W F => f (full (back z.1) z.2.2,full z.1 z.2.1)
  change (crossing W F).E g = (((crossing W F).map _).E f + _)/2
  rw [Draw.map_E,menu,Draw.map_E]
  change (crossing W F).E g = ((crossing W F).E g +
    (crossing W F).E (fun z => g (back z.1,z.2.2,z.2.1)))/2
  rw [crossing_swap]
  ring
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Price the initial discrepancies by the true route and full marginal moments. -/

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
open ScalePrice Stack Connes.Dinur
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
variable (ψ : ι × κ → ℂ) {h μ t a p d c u l : ℝ}
  (r : Sector.Rate h μ t a p d c u l) (w : CrossBudget price k T)

def moment (s : Style) (f : (ι × κ → ℂ) → ℝ) :=
  ((e.menu.side s).E (fun x => f (S.u x))+(e.menu.side s).E (fun x => f (S.v x)))/2

def motion (s : Style) := moment S s (fun v => N₂ (ψ-v))

def drift (s : Style) := moment S s (fun v => RI ψ (ψ-v))

lemma crossing_moment (f : (ι × κ → ℂ) → ℝ) :
    (crossing W F).E (fun z =>
      (f (S.v (full z.1 z.2.1))+f (S.u (full (back z.1) z.2.2)))/2) =
      moment S .full f := by
  simp only [moment,menu,Draw.map_E]
  exact crossing_split (fun z => f (S.u (full z.1 z.2))) (fun z => f (S.v (full z.1 z.2)))

lemma crossing_route :
    (crossing W F).E (fun z =>
      ((routeR S P b z.1 z.2.1).bad 0+(routeL S Q b (back z.1) z.2.2).bad 0)/2) =
      (routes S P Q b).bad 0 := by
  rw [route_bad]
  exact crossing_split (fun z => (routeL S Q b z.1 z.2).bad 0)
    (fun z => (routeR S P b z.1 z.2).bad 0)

include r w in
theorem initial_average :
    Sector.weight*payoff ψ (marked P b.ok) (marked Q b.ok) (clash b) ≤
      c*success ψ (marked P b.ok) (marked Q b.ok)+
      (d*(routes S P Q b).bad 0+μ*motion S ψ .full+h^2*t^2/(4*μ)*N₂ ψ+
       h*t*drift S ψ .full+(1/p)*(T*(fair e.menu.B).E (paid S k))) := by
  have m := (crossing W F).mono (fun z => initial_fee S P Q b ψ r w z.1 z.2.1 z.2.2)
  simp only [Draw.add,Draw.scale,Draw.const,crossing_one (costEdge P Q b ψ),
    crossing_one (goodEdge P Q b ψ),cost_mean,good_mean,crossing_route,
    crossing_moment S (fun v => N₂ (ψ-v)),crossing_moment S (fun v => RI ψ (ψ-v))] at m
  rw [← crossing_bill (paid S k),drift,motion]
  simp only [paid,add_assoc] at m ⊢
  exact m
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! The tangent to the two-success test, including the imbalance of the decoders. -/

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
open ScalePrice Stack Connes.Dinur
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
variable (ψ : ι × κ → ℂ) {h μ t a p d c u l : ℝ}
  (r : Sector.Rate h μ t a p d c u l) (w : CrossBudget price k T)

def Scored (b : e.Ledger L) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (v : Addr W → Addr W → R → R → Bool)
      (g : Addr W → Prop) (f : Addr W → L → R),
    Rare g ∧ Screen v ∧ Catches g f f v (clash b)

def dropout := N₂ ψ-success ψ (marked P b.ok) (marked Q b.ok)

def skew := imbalance ψ (marked P b.ok) (marked Q b.ok)

def tangent (τ c : ℝ) := 2*τ-1/128-(1-1/128)*0.002249-c

def earned (τ c : ℝ) := tangent τ c-τ^2-(1-1/128)*0.000102703

include w r in
theorem score (test : Scored b) (τ : ℝ) :
    earned τ c*N₂ ψ ≤
      tangent τ c*dropout P Q b ψ+skew P Q b ψ+
      (d*(routes S P Q b).bad 0+μ*motion S ψ .full+h^2*t^2/(4*μ)*N₂ ψ+
       h*t*drift S ψ .full+(1/p)*(T*(fair e.menu.B).E (paid S k))) := by
  obtain ⟨R,_,v,g,f,hg,hv,hf⟩ := test
  exact colored ψ (marked P b.ok) (marked Q b.ok) g f f hg hv hf τ
    (c:=c) (initial_average S P Q b ψ r w)
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Transfer the weighted start comparison through the recovered single record. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.SumTest
open Wire Finset
open ScalePrice.SumTest (Degree)
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Codes Signal Protocol

namespace Link
variable {W R : Type} [Fintype W] [Nonempty W] [Fintype R]
    [Fintype F] [DecidableEq F]
    {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} {D : Sites E s} (L : Link D W R)

theorem scored (b : Kit F) (q : Fintype.card F = 2^18)
    (r : Rare L.gate) (t : Screen L.V) : Scored (L.ledger b q) := by
  refine ⟨R,inferInstance,L.V,L.gate,fun x l => L.get x (Codes.get s D l),r,t,?_,?_⟩
  · intro i j a c
    apply Draw.nn
    intro w
    split <;> norm_num
  intro i j diff gi gj a c e
  have h := L.separate i j diff gi gj (Codes.get s D a) (Codes.get s D c) e
  apply le_trans (sub_le_sub_left h 1)
  rw [← (Draw.uniform Weight).const 1,← Draw.sub]
  apply Draw.mono
  intro w
  simp only [ledger,Draw.const]
  split <;> norm_num

end Link
end MIPStar.GapFormal.HalfGap.SumTest
end

/-! The centered failure estimate, retaining the signed linear term at each vertex. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Sector
open Signal Image Moving ScalePrice Connes.Dinur Connes.Dinur.Bridge
open BridgeJoin (sq_nonnegative)
open BridgeWalsh (ip ip_adj ip_adj' ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l
  ip_smul_r cauchy sq_sub sq_scale)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "RI" => BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 4096
variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {H K R B : Stack A ι} (x v : ι → ℂ)

structure Shift (M j ω a c v : ℝ) : Prop where
  move : 1 < M
  fail : 0 < c
  var : 0 < v
  budget : a ≤ j-j^2/(4*c)-(M*j^2-2*j*ω)/(4*v)
variable {M j ω a c r : ℝ} (s : Shift M j ω a c r) {F : Op ι} (hf : Orth F)
  (m C : ι → ℂ) {V : ℝ}

include hf in
omit [DecidableEq ι] in
lemma failure_pair :
    RI (F *ᵥ x) (F *ᵥ C) = RI (F *ᵥ x) C := by
  rw [ip_adj',hf.star,mulVec_mulVec,hf.sq]

include s hf in
theorem Shift.translate (h : N₂ (m-C) ≤ (M-1)*V) :
    a*N₂ (F *ᵥ x) ≤ c*N₂ (F *ᵥ C)+r*(V+N₂ (x-m))+
      ω^2/(4*r)*N₂ x+ω*RI x (x-m) := by
  let y := F *ᵥ x
  have hy : RI y x = N₂ y := (ip_sym ..).trans (hf.energy x).symm
  have hc := split y (F *ᵥ C) j s.fail
  unfold y at hc
  rw [failure_pair x hf] at hc
  have h₁ : j*RI y (m-C) ≤ r*V+(M-1)*j^2/(4*r)*N₂ y := by
    have r₀ := s.var
    have hm := sub_pos.mpr s.move
    refine (split y (m-C) j (div_pos r₀ hm)).trans ?_
    have ht := mul_le_mul_of_nonneg_left h (div_pos r₀ hm).le
    rw [← mul_assoc,div_mul_cancel₀ _ hm.ne'] at ht
    convert add_le_add ht (le_refl ((M-1)*j^2/(4*r)*N₂ y)) using 2
    field_simp
  have h₂ := split (j • y-ω • x) (x-m) 1 s.var
  rw [ip_sub_l,ip_smul_l,ip_smul_l,sq_sub (j • y),
    sq_scale,sq_scale,ip_smul_l,ip_smul_r,hy] at h₂
  have h₃ : a*N₂ y ≤ (j-j^2/(4*c)-(M*j^2-2*j*ω)/(4*r))*N₂ y :=
    mul_le_mul_of_nonneg_right s.budget (sq_nonnegative _)
  rw [ip_sub_r] at h₁
  rw [ip_sub_r,hy] at h₂
  change j*RI y C ≤ _ at hc
  change _ ≤ c*N₂ (F *ᵥ C)+j^2/(4*c)*N₂ y at hc
  change a*N₂ y ≤ _
  simp only [div_eq_mul_inv] at hc h₁ h₂ h₃ ⊢
  linarith only [hc,h₁,h₂,h₃]
end MIPStar.GapFormal.HalfGap.Sector
end

/-! Using distances to the common center at an arbitrary marginal. -/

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
open ScalePrice.Stack (flip_sub)
variable {X : Type} [Fintype X] (p : Draw X) (u v : X → ι → ℂ) (x : ι → ℂ)

omit [DecidableEq ι] in
lemma frame_squares :
    p.variation p u v x =
      (p.E (fun a => N₂ (x-u a))+p.E (fun a => N₂ (x-v a)))/2 := by
  rw [Draw.variation,Draw.spread,Draw.spread]
  congr 2
  · exact p.cong fun _ => flip_sub ..
  · exact p.cong fun _ => flip_sub ..

lemma frame_move :
    p.variation p u v (p.center p u v)+N₂ (x-p.center p u v) =
    (p.E (fun a => N₂ (x-u a))+p.E (fun a => N₂ (x-v a)))/2 := by
  rw [← frame_squares,p.polarize,p.polarize,flip_sub x,sub_self]
  simp [BridgeJoin.sq]

lemma frame_bound :
    N₂ (x-p.center p u v) ≤
      (p.E (fun a => N₂ (x-u a))+p.E (fun a => N₂ (x-v a)))/2 := by
  rw [← frame_move]
  apply le_add_of_nonneg_left
  exact div_nonneg (add_nonneg (p.spread_nn ..) (p.spread_nn ..)) (by norm_num)
end MIPStar.GapFormal.HalfGap
end

/-! The two failure effects share the same change of center. -/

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
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "D₀" => Draw.uniform (Addr W)
variable (i : Addr W) (ψ : ι × κ → ℂ)

omit [Fintype W] [Nonempty W] [DecidableEq F] in
/-- The success effect and the abstaining outcomes partition the decoder. -/
lemma marked_failure : failure (P i) b.ok = 1-(marked P b.ok i).effect := by
  apply eq_sub_iff_add_eq.mpr
  unfold ScalePrice.Decoder.failure HalfGap.Report.effect
  rw [BridgeWalsh.select,← sum_add_distrib,← (P i).sum]
  apply sum_congr rfl
  intro l _
  by_cases h : b.ok l <;> simp [marked,h]

def blank :=
  (N₂ (failL (P i) b.ok *ᵥ ψ)+N₂ (failR (Q i) b.ok *ᵥ ψ))/2

omit [Fintype W] [Nonempty W] [DecidableEq F] in
lemma blank_eq : blank P Q b i ψ =
    (pair ψ (failure (P i) b.ok) 1+pair ψ 1 (failure (Q i) b.ok))/2 := by
  rw [blank,(left_orth ..).energy,(right_orth ..).energy]
  rfl

lemma blank_total : (D₀).E (fun i => blank P Q b i ψ) = dropout P Q b ψ := by
  simp only [blank_eq,marked_failure,pair_sub_l,pair_sub_r,pair_one,div_eq_mul_inv,
    Draw.scale',Draw.add,Draw.sub,Draw.const,dropout,success]
  ring
variable {M j ω a c r : ℝ} (s : Sector.Shift M j ω a c r) (m C : ι × κ → ℂ) {V : ℝ}

include s in
omit [Fintype W] [Nonempty W] [DecidableEq F] in
theorem local_shift (h : N₂ (m-C) ≤ (M-1)*V) :
    a*blank P Q b i ψ ≤ c*blank P Q b i C + r*(V+N₂ (ψ-m))+
      ω^2/(4*r)*N₂ ψ+ω*RI ψ (ψ-m) := by
  rw [blank,blank]
  linarith only [s.translate ψ (left_orth (P i) b.ok) m C h,
    s.translate ψ (right_orth (Q i) b.ok) m C h]
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! A same-vertex success comparison before the two addresses are separated. -/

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

namespace Report
variable {A B : Type} [Fintype A] [Fintype B]
  (P : Report A ι) (Q : Report B κ) (x m : ι × κ → ℂ)

def alone := pair x P.effect (1-Q.effect)+pair x (1-P.effect) Q.effect

lemma contrast :
    N₂ (P.vl x-Q.vr x) ≤ P.alone Q x := by
  rw [sq_sub,Report.cross,alone,pair_sub_r,pair_sub_l]
  have l := P.vl_bound x
  have r := Q.vr_bound x
  rw [Report.ip_l] at l
  rw [Report.ip_r] at r
  linarith only [l,r]

lemma activity : P.alone Q x ≤ N₂ x := by
  have l := pair_nn x (sub_nonneg.mpr P.bound) (sub_nonneg.mpr Q.bound)
  have r := pair_nn x P.nn Q.nn
  rw [alone,pair_sub_r,pair_sub_l]
  rw [pair_sub_r,pair_sub_l,pair_one,pair_sub_l] at l
  unfold effect at r ⊢
  linarith only [l,r]

lemma share {β : ℝ} (h : 0 < β) :
    N₂ (P.vl x-Q.vr x) ≤ (1+1/β)*P.alone Q m+(1+β)*N₂ (x-m) := by
  let a := P.vl m-Q.vr m
  let z := P.vl (x-m)-Q.vr (x-m)
  have e : P.vl x-Q.vr x = a+z := by
    unfold a z vl vr
    rw [mulVec_sub,mulVec_sub]
    abel
  rw [e,sq_plus]
  have s := Sector.split a z 2 h
  have ha : N₂ a ≤ P.alone Q m := P.contrast _ _
  have hz : N₂ z ≤ N₂ (x-m) := (P.contrast _ _).trans (P.activity _ _)
  rw [show (2:ℝ)^2/(4*β) = 1/β by ring] at s
  linarith only [s,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+1/β by positivity),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+β by positivity)]
variable {W : Type} [Fintype W] [Nonempty W]
  (H : Addr W → Report A ι) (K : Addr W → Report B κ)
  (y : Addr W → ι × κ → ℂ)
local notation "U" => Draw.uniform (Addr W)

theorem average {β : ℝ} (h : 0 < β) :
    imbalance x H K ≤ (1+1/β)*((U).E (fun i => (H i).alone (K i) (y i))/4)+
      ((1+β)/4)*(U).E (fun i => N₂ (x-y i)) := by
  have e := ((U).jensen (fun i => (H i).vl x-(K i).vr x)).trans
    ((U).mono fun i => share (H i) (K i) x (y i) h)
  rw [mean_diff,Draw.add,Draw.scale,Draw.scale] at e
  rw [imbalance,diff]
  linarith only [e]

end Report
end MIPStar.GapFormal.HalfGap
end

/-! The Juniper correction under the independent prompt law. -/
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
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "D₀" => Draw.uniform (Addr W)
variable (i : Addr W) (ψ : ι × κ → ℂ)
local notation "ξ" => Menu.center S
open Connes.Dinur.BridgeWalsh (ip_smul_r ip_sub_r ip_sym)

def sideAt (i : Addr W) := Pool.side (e.localTests i)

def mixed (i : Addr W) := (sideAt (e:=e) i).center (sideAt (e:=e) i) S.u S.v

def lineMid (i : Addr W) := (e.localTests i).line.center (e.localTests i).line S.u S.v

def turbulence (i : Addr W) :=
  (sideAt (e:=e) i).variation (sideAt (e:=e) i) S.u S.v (mixed S i)

def atPoint (i : Addr W) (f : (ι × κ → ℂ) → ℝ) :=
  ((sideAt (e:=e) i).E (fun x => f (S.u x))+(sideAt (e:=e) i).E (fun x => f (S.v x)))/2

def light (f : (ι × κ → ℂ) → ℝ) :=
  HalfGap.W.u*moment S .line f+(1-HalfGap.W.u)*moment S .batch f

lemma at_average (f : (ι × κ → ℂ) → ℝ) :
    (D₀).E (fun i => atPoint S i f) = light S f := by
  simp only [atPoint,sideAt,Pool.side,blend_E,light,moment,menu,Draw.bind_E,
    div_eq_mul_inv,Draw.scale',Draw.add,Draw.scale]
  ring

lemma split_mean (f : (ι × κ → ℂ) → ℝ) :
    (e.menu.ν.E (fun x => f (S.u x))+e.menu.ν.E (fun x => f (S.v x)))/2 =
      (1-HalfGap.W.ν .full)*light S f+HalfGap.W.ν .full*moment S .full f := by
  have a : HalfGap.W.ν .line = (1-HalfGap.W.ν .full)*HalfGap.W.u := by
    norm_num [HalfGap.W.ν,HalfGap.W.L,HalfGap.W.F,HalfGap.W.ind,HalfGap.W.both,HalfGap.W.u]
  have z : HalfGap.W.ν .batch = (1-HalfGap.W.ν .full)*(1-HalfGap.W.u) := by
    norm_num [HalfGap.W.ν,HalfGap.W.R,HalfGap.W.F,HalfGap.W.ind,HalfGap.W.both,HalfGap.W.u]
  rw [Menu.nu_E,Menu.nu_E,a,z]
  unfold light moment
  ring

lemma slip :
    RI ψ (ψ-mixed S i) = atPoint S i (fun x => RI ψ (ψ-x)) := by
  simp only [atPoint,mixed,Draw.center,ip_sub_r,ip_smul_r,ip_add_r,Draw.mean_ip,
    Draw.sub,Draw.const]
  ring

def rho := HalfGap.W.ν .full/(1-HalfGap.W.ν .full)

theorem mean_drift :
    (D₀).E (fun i => RI ξ (ξ-mixed S i)) = -(rho*drift S ξ .full) := by
  have h := split_mean S (fun x => RI ξ (ξ-x))
  have hd := ip_sub_r ξ ξ (e.menu.ν.center e.menu.ν S.u S.v)
  have hz : RI ξ (ξ-e.menu.ν.center e.menu.ν S.u S.v) = 0 := by
    change RI ξ (ξ-ξ) = 0
    rw [ip_sub_r,sub_self]
  rw [hd] at hz
  simp only [Draw.center,ip_smul_r,ip_add_r,Draw.mean_ip] at hz
  simp only [slip,at_average,drift,rho,div_mul_eq_mul_div,← neg_div]
  apply (eq_div_iff (show 1-HalfGap.W.ν .full ≠ 0 by
    norm_num [HalfGap.W.ν,HalfGap.W.ind,HalfGap.W.F,HalfGap.W.both])).mpr
  simp only [ip_sub_r,Draw.sub,Draw.const] at h ⊢
  linarith only [h,hz]
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Split the independent charge into the mixed and full variances. -/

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
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "D₀" => Draw.uniform (Addr W)
variable (i : Addr W) (ψ : ι × κ → ℂ)
local notation "ξ" => Menu.center S
open Connes.Dinur.BridgeWalsh (ip_smul_r ip_sub_r ip_sym ip_self)

def partialSpread := light S (fun x => N₂ (ψ-x))

lemma mixed_spread :
    (D₀).E (fun i => turbulence S i+N₂ (ψ-mixed S i)) = partialSpread S ψ := by
  rw [partialSpread,← at_average]
  exact Draw.cong _ fun i => frame_move (sideAt (e:=e) i) S.u S.v ψ

lemma native_spread : Menu.spread S =
    (1-HalfGap.W.ν .full)*partialSpread S ξ+HalfGap.W.ν .full*motion S ξ .full := by
  rw [Menu.spread,frame_squares]
  exact split_mean S (fun x => N₂ (ξ-x))

omit [DecidableEq F] in
lemma line_spread : (D₀).E (fun i => N₂ (ψ-lineMid S i)) ≤ motion S ψ .line := by
  have e := (D₀).mono (fun i => frame_bound (e.localTests i).line S.u S.v ψ)
  simp only [motion,moment,menu,Draw.bind_E,div_eq_mul_inv,Draw.scale',Draw.add] at e ⊢
  exact e

omit [DecidableEq F] in
lemma motion_pos (s : ScalePrice.Style) : 0 ≤ motion S ψ s :=
  div_nonneg (add_nonneg (Draw.nn _ fun _ => sq_nonnegative _)
    (Draw.nn _ fun _ => sq_nonnegative _)) (by norm_num)

lemma part_line : HalfGap.W.u*motion S ψ .line ≤ partialSpread S ψ := by
  exact le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr HalfGap.W.mixWeights.2.2.2.2.1.le) (motion_pos S ψ .batch))

omit [DecidableEq F] in
theorem separation (f : Basics price) :
    Menu.spread S ≤ 0.627501*e.menu.independent.E (fun z => S.D z.1 z.2) := by
  have m := (e.menu.ν.independent e.menu.ν S.u S.v).trans
    (e.menu.ν.mono fun x => e.menu.ν.mono fun y => f.shift S x y)
  simp only [Draw.scale,HS.Fine.sep] at m
  rw [Menu.independent,Draw.product_E,Menu.spread,Menu.center]
  linarith only [m]
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Average the failure price before canceling the two linear terms. -/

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
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "D₀" => Draw.uniform (Addr W)
variable (i : Addr W) (ψ : ι × κ → ℂ)
local notation "ξ" => Menu.center S
open Connes.Dinur.BridgeWalsh (ip_smul_r ip_sub_r ip_sym ip_self)
variable {M j ω a c r : ℝ} (s : Sector.Shift M j ω a c r)
  (C : Addr W → ι × κ → ℂ)

def abstained := (D₀).E (fun i => blank P Q b i (C i))

def displaced (M : ℝ) := ∀ i, N₂ (mixed S i-C i) ≤ (M-1)*turbulence S i

include s in
theorem shift_average (h : displaced S C M) :
    a*dropout P Q b ξ ≤ c*abstained P Q b C + r*partialSpread S ξ+
      ω^2/(4*r)*N₂ ξ-ω*(rho*drift S ξ .full) := by
  have k := (D₀).mono (fun i => local_shift P Q b i ξ s (mixed S i) (C i) (h i))
  rw [Draw.scale,Draw.add,Draw.add,Draw.add,Draw.scale,Draw.scale,Draw.const,Draw.scale,
    blank_total,mixed_spread,mean_drift] at k
  rw [abstained,sub_eq_add_neg,← mul_neg]
  exact k

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end
