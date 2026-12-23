import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Charge
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775

/-! Fund the prefix comparison and sharpen the two-sided displacement charge. -/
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
open HS.Fine
open ScalePrice (Support)

lemma separation_charge : Charge 1 1 sep := by
  apply Charge.check (2/sep) 11
  all_goals norm_num [sep,Charge.partialExp,sum_range_succ,Nat.factorial]

structure Basics (price : J → Penalty) : Prop where
  dist : Funds price 1 1 sep
  half : Penalty.projected ∈ Set.range price

structure PrefixBudget (price : J → Penalty) (k T : ℝ) : Prop extends Basics price where
  pos : 0 < k
  small : k ≤ 2
  short : Support k T
  pay : Funds price 1 (1/(k*T-1)) T

lemma PrefixBudget.nn (b : PrefixBudget price k T) : 0 ≤ T :=
  (b.short.funds.pos.trans b.short.funds.cost).le
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B}

/-- The exterior contributes its norm only once (eq:0628). -/
theorem Basics.shift (f : Basics price) (S : Exposure G price ι κ) (x : X) (y : Y) :
    BridgeJoin.sq (S.u x - S.v y) ≤ sep*S.D x y := by
  let R := S.both x y
  let a := S.z x y - S.u x
  let b := S.z x y - S.v y
  have h : 0 ≤ BridgeJoin.sq (R *ᵥ a + R *ᵥ b) := sq_nonnegative _
  have hp : BridgeWalsh.ip (R *ᵥ a) (R *ᵥ b) = BridgeWalsh.ip a b := S.exterior x y
  have e : S.u x - S.v y = b-a := by unfold a b; abel
  rw [sq_plus,hp] at h
  rw [e,sq_sub,BridgeWalsh.ip_sym b a]
  have m := f.dist.use (S.cost x y)
    (add_nonneg (sq_nonnegative _) (sq_nonnegative _))
  simp only [one_mul] at m
  refine le_trans ?_ m
  change _ ≤ BridgeJoin.sq a + BridgeJoin.sq b +
    (BridgeJoin.sq (R *ᵥ a) + BridgeJoin.sq (R *ᵥ b))
  linarith only [h]
open ScalePrice
open ScalePrice.Stack
variable {L : Type} [Fintype L] [DecidableEq L] (b : PrefixBudget price k T)
  (S : Exposure G price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)
include b

/-- Both directions of the full/prefix transfer and both disagreement costs on the corresponding
one-prompt vectors (eq:shortprefix). -/
theorem prefix_change (sep : Signal.Separate S)
    (h : ∀ u v, G.V x y u v = true → f u = g v) :
    let E := ScalePrice.Stack.miss (readL (S.P x) f) (readR (S.Q y) g)
    let R := S.both x y
    let z := T*(k*Signal.loss S x y+S.D x y)
    N₂ (S.v y-(1-E) *ᵥ (R *ᵥ S.u x)) ≤ z ∧
    N₂ (S.u x-(1-E) *ᵥ (R *ᵥ S.v y)) ≤ z ∧
    N₂ (E *ᵥ S.u x) ≤ z ∧ N₂ (E *ᵥ S.v y) ≤ z := by
  obtain ⟨U,V,hd,cu,cv⟩ := sep x y
  have hu := (sq_nonnegative _).trans cu.full
  have hv := (sq_nonnegative _).trans cv.full
  let j := fun a c => decide (f a ≠ g c)
  let E := losing (S.P x) (S.Q y) j
  have hi : N₂ (E *ᵥ S.z x y) ≤ Signal.loss S x y :=
    restrict_event (good:=G.V x y) (S.P x) (S.Q y) j (fun a c e => by simp [j,h a c e]) _
  have he := losing_orth (S.P x) (S.Q y) j
  have hc := losing_comm (S.P x) (S.Q y) j
  have ht := (b.short.funds.pos.trans b.short.funds.cost).le
  have hp := S.orth x y
  have hz := S.fix_z x y
  dsimp only
  rw [read_miss,hd]
  change N₂ (S.v y-(1-E) *ᵥ (S.both x y *ᵥ S.u x)) ≤ _ ∧
    N₂ (S.u x-(1-E) *ᵥ (S.both x y *ᵥ S.v y)) ≤ _ ∧
    N₂ (E *ᵥ S.u x) ≤ _ ∧ N₂ (E *ᵥ S.v y) ≤ _
  refine ⟨?_,?_,?_,?_⟩
  · exact (Forward.transfer hp he hc hz b.short b.small b.pay b.half cu cv).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hi b.pos.le) _) ht)
  · refine (Forward.transfer hp he hc hz b.short b.small b.pay b.half cv cu).trans ?_
    rw [add_comm V U]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hi b.pos.le) _) ht
  · exact (Forward.one_change hp he hc hz b.short b.pay cu).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi b.pos.le)
        (le_add_of_nonneg_right hv)) ht)
  · exact (Forward.one_change hp he hc hz b.short b.pay cv).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi b.pos.le)
        (le_add_of_nonneg_left hu)) ht)
end MIPStar.GapFormal.HalfGap
end

/-! Conditional prefix payments for both placements of the full prompt. -/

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
open HS HS.Fine
variable {X Y A B L : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]
  {G : Game X Y A B} (k : ℝ)
  (S : Exposure G price ι κ) (x : X) (y : Y)

def localBill := k*Signal.loss S x y+S.D x y

lemma localBill_nn (hk : 0 ≤ k) : 0 ≤ localBill k S x y :=
  add_nonneg (mul_nonneg hk (event_nn _ _ _ _)) (S.nonneg x y)
variable {k} (b : PrefixBudget price k T)
  (f : A → L) (g : B → L)
  (hs : Signal.Separate S) (h : ∀ u v, G.V x y u v = true → f u = g v)
include b hs h

/-- Derive all three transfer estimates with the full prompt on the left (eq:Efull). -/
theorem full_left :
    Pass (HS.coarse (S.P x).toProjectors f) (flipped (HS.coarse (S.Q y).toProjectors g))
      (HS.rect (S.v y)) (HS.rect (S.u x)) T (localBill k S x y) := by
  obtain ⟨_,hf,_,he⟩ := HalfGap.prefix_change b S x y f g hs h
  refine ⟨⟨(S.P x).cut,⟨(S.P x).hermitian,(S.P x).twice⟩,commute_cut _ _,?_⟩,?_,?_⟩
  · rw [← left_only (S.P x) (S.Q y) (S.fix_v y),← apply_left,← HS.matched,
      ← rect_sub,rect_sq]
    exact hf
  · rw [matched_wrong]
    exact he
  · rw [← rect_sub,rect_sq]
    exact (b.shift S x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg b.pos.le (event_nn _ _ _ _))) sep_pos.le)

/-- Derive the same estimates with the full prompt on the right (eq:Efull). -/
theorem full_right :
    Pass (HS.coarse (S.Q y).toProjectors g) (flipped (HS.coarse (S.P x).toProjectors f))
      (HS.rect (S.u x))ᵀ (HS.rect (S.v y))ᵀ T (localBill k S x y) := by
  obtain ⟨hf,_,he,_⟩ := HalfGap.prefix_change b S x y f g hs h
  refine ⟨⟨(S.Q y).cut,⟨(S.Q y).hermitian,(S.Q y).twice⟩,commute_cut _ _,?_⟩,?_,?_⟩
  · rw [← right_only (S.P x) (S.Q y) (S.fix_u x),← apply_right,← HS.matched,
      ← Matrix.transpose_sub,transpose_sq,← rect_sub,rect_sq]
    exact hf
  · rw [matched_wrong']
    exact he
  · rw [← Matrix.transpose_sub,transpose_sq,HS.diff,HS.dot_sym,add_comm (sqF (HS.rect (S.v y))),
      ← HS.diff,← rect_sub,rect_sq]
    exact (b.shift S x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg b.pos.le (event_nn _ _ _ _))) sep_pos.le)

end MIPStar.GapFormal.HalfGap
end

/-! Joint paths on both physical orientations and the ledger after a prefix. -/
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
open ScalePrice (coin coin_E)

/-- The transcript measured against the right decoder. -/
def routeL (i : Pair (Addr W)) (r : Packet F) : Route :=
  Route.measured b.ok (e.tell i r) (b.truth i r)
    (S.P (full i r)).toProjectors (HS.flipped (Q (front i)))
    (HS.rect (S.u (full i r)))

/-- The transcript measured against the left decoder. -/
def routeR (i : Pair (Addr W)) (r : Packet F) : Route :=
  Route.measured b.ok (e.tell i r) (b.truth i r)
    (S.Q (full i r)).toProjectors (HS.flipped (P (front i)))
    (HS.rect (S.v (full i r)))ᵀ

def routes := Route.mean (tape W F) fun z =>
  Route.mean coin fun o => if o then routeR S P b z.1 z.2 else routeL S Q b z.1 z.2

lemma route_bad (j : Fin 17) :
    (routes S P Q b).bad j =
      ((tape W F).E (fun z => (routeL S Q b z.1 z.2).bad j)+
       (tape W F).E (fun z => (routeR S P b z.1 z.2).bad j))/2 := by
  simp only [routes,Route.mean,coin_E,Bool.false_eq_true,if_false,if_true,
    div_eq_mul_inv,Draw.scale',Draw.add]

lemma route_turn (j : Fin 16) :
    (routes S P Q b).turn j =
      ((tape W F).E (fun z => (routeL S Q b z.1 z.2).turn j)+
       (tape W F).E (fun z => (routeR S P b z.1 z.2).turn j))/2 := by
  simp only [routes,Route.mean,coin_E,Bool.false_eq_true,if_false,if_true,
    div_eq_mul_inv,Draw.scale',Draw.add]
variable (j : Fin 16) (i : Pair (Addr W)) (u : Path F) (z : Packet F)

omit [Fintype W] [Nonempty W] [Fintype L] in
lemma true_left : b.truth i (join j u z) j.castSucc =
    fun l => e.incoming j z.1 (e.total (b.reports i j (past j u) l)) := by
  funext l
  exact congrArg Prod.fst (b.agree j u z i l)

omit [Fintype W] [Nonempty W] [Fintype L] in
lemma true_right : b.truth i (join j u z) j.succ =
    fun l => e.outgoing j z.1 (b.reports i j (past j u) l) := by
  funext l
  exact congrArg Prod.snd (b.agree j u z i l)
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Average the fixed-prefix estimates and recover the inspected C cost. -/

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
open ScalePrice (coin coin_E two_prices)
open HS.Fine (stageFee stageFee_nn)

/-- The homogeneous two-term bound is stable under arbitrary mixtures (eq:Efull). -/
structure StageBound (T x y b : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  price : √b ≤ stageFee T*√x+√δ*√y

namespace StageBound

/-- Average compatible stage bounds over a finite draw (eq:Efull). -/
theorem mean {K : Type} [Fintype K] (p : Draw K) {T : ℝ} {x y b : K → ℝ}
    (h : ∀ z, StageBound T (x z) (y z) (b z)) : StageBound T (p.E x) (p.E y) (p.E b) :=
  ⟨p.nn (fun z => (h z).xn),p.nn (fun z => (h z).yn),
    two_prices p (stageFee_nn _) (sqrt_nonneg _) (fun z => (h z).xn)
      (fun z => (h z).yn) (fun z => (h z).price)⟩

/-- Combine the two physical orientations of a stage with equal weights (eq:Efull). -/
theorem half {T x y b v w u : ℝ} (h : StageBound T x y b) (g : StageBound T v w u) :
    StageBound T ((x+v)/2) ((y+w)/2) ((b+u)/2) := by
  have e := mean coin (T:=T) (x:=fun o => if o then v else x)
    (y:=fun o => if o then w else y) (b:=fun o => if o then u else b)
    (by intro o; cases o; exact h; exact g)
  simpa only [coin_E,Bool.false_eq_true,if_false,if_true] using e
end StageBound

omit [DecidableEq F] in
lemma price_law (x y b : Pair (Addr W) → Packet F → ℝ) (j : Fin 16)
    (g : ∀ i u, StageBound T ((data F).E fun z => x i (join j u z))
      ((data F).E fun z => y i (join j u z)) ((data F).E fun z => b i (join j u z))) :
    StageBound T ((tape W F).E fun z => x z.1 z.2)
      ((tape W F).E fun z => y z.1 z.2) ((tape W F).E fun z => b z.1 z.2) := by
  unfold tape
  rw [Draw.product_E,Draw.product_E,Draw.product_E]
  refine StageBound.mean (sample W) fun i => ?_
  rw [← merged j (x i),← merged j (y i),← merged j (b i)]
  exact StageBound.mean (Draw.uniform (Path F)) (g i)
variable (k : ℝ)

def feeL (i : Pair (Addr W)) (r : Packet F) (j : Fin 16) :=
  localBill k S (full i r) (prev i r j)

def feeR (i : Pair (Addr W)) (r : Packet F) (j : Fin 16) :=
  localBill k S (prev i r j) (full i r)

def stage (j : Fin 16) :=
  ((tape W F).E (fun z => feeL S k z.1 z.2 j)+
    (tape W F).E (fun z => feeR S k z.1 z.2 j))/2

def paid (x : Prompt (Addr W) F × Prompt (Addr W) F) := localBill k S x.1 x.2

omit [DecidableEq F] in
lemma average_stage : stages.E (stage S k) = (ScalePrice.fair e.menu.C).E (paid S k) := by
  rw [ScalePrice.fair_E]
  unfold stage
  simp only [menu,Draw.map_E,Draw.product_E,feeL,feeR,paid,
    div_eq_mul_inv,Draw.scale',Draw.add,Prod.swap_prod_mk]
  rw [stages.flip (tape W F),stages.flip (tape W F)]

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! sec:colors, eq:colortest. Compare success on an edge with the two marginal
successes and the imbalance at one common vector. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Image Connes.Dinur Connes.Dinur.BridgeWalsh
open ScalePrice.Wire (uniform_prod)
set_option maxHeartbeats 900000
local notation "U" => Draw.uniform
local notation "N₂" => BridgeJoin.sq
variable {ι : Type} [Fintype ι] (x : ι → ℂ)
  {W : Type} [Fintype W] [Nonempty W] (a b : Addr W → ι → ℂ)

lemma tangent (u v : ι → ℂ) (t : ℝ) :
    t*(ip u x+ip v x) - t^2*N₂ x - N₂ (u-v)/4 ≤ ip u v := by
  have h := BridgeJoin.sq_nonnegative (u+v-(2*t:ℝ) • x)
  rw [sq_sub,sq_scale,ip_smul_r,ip_add_l,sq_plus] at h
  rw [sq_sub]
  linarith only [h]

def jointScore := (edges W).E (fun z => ip (a z.1) (b z.2))

def sideScore := ((U (Addr W)).E (fun i => ip (a i) x) +
                    (U (Addr W)).E (fun i => ip (b i) x))/2

def diff := N₂ ((U (Addr W)).mean a - (U (Addr W)).mean b)/4

theorem color_test (t : ℝ)
    (ha : ∀ i, N₂ (a i) ≤ ip (a i) x) (hb : ∀ i, N₂ (b i) ≤ ip (b i) x) :
    (2*t-1/128)*sideScore x a b - t^2*N₂ x - diff a b ≤
      (1-1/128)*jointScore a b := by
  let r (c d : Color) :=
    (U W).E (fun i => (U W).E (fun j => ip (a (c,i)) (b (d,j))))
  have e : ip ((U (Addr W)).mean a) ((U (Addr W)).mean b) =
      (U Color).E (fun c => (U Color).E (r c)) := by
    rw [Draw.ip_mean,uniform_prod]
    refine Draw.cong _ fun c => ?_
    rw [← (U W).flip (U Color) (fun i d => (U W).E fun j => ip (a (c,i)) (b (d,j)))]
    exact Draw.cong _ fun i => by rw [Draw.mean_ip,uniform_prod]
  have same : (U Color).E (fun c => r c c) ≤ sideScore x a b := by
    unfold sideScore
    rw [uniform_prod,uniform_prod,← Draw.add,div_eq_mul_inv,← Draw.scale']
    refine Draw.mono _ fun c => ?_
    have u := (U W).mono (f:=fun i => (U W).E fun j => ip (a (c,i)) (b (c,j)))
      (g:=fun i => (U W).E fun j => (ip (a (c,i)) x + ip (b (c,j)) x)*2⁻¹) (fun i =>
        (U W).mono fun j => by
          have h := BridgeJoin.sq_nonnegative (a (c,i)-b (c,j))
          rw [sq_sub] at h
          linarith only [h,ha (c,i),hb (c,j)])
    simpa only [r,Draw.scale',Draw.add,Draw.const] using u
  have k := tangent x ((U (Addr W)).mean a) ((U (Addr W)).mean b) t
  rw [e,decomposition,Draw.ip_mean,Draw.ip_mean] at k
  have u : offColors.E (fun z => r z.1 z.2) = jointScore a b :=
    (edges_eq W (fun z => ip (a z.1) (b z.2))).symm
  rw [u] at k
  unfold sideScore diff at *
  linarith only [same,k]

end MIPStar.GapFormal.HalfGap
end

/-! sec:colors. Apply the tangent to the actual submeasurement effects on a common state. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 900000
local notation "U" => Draw.uniform
local notation "N₂" => BridgeJoin.sq
variable {ι κ A B : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype A] [Fintype B] (ψ : ι × κ → ℂ)
namespace Report

def effect (P : Report A ι) := ∑ u, P.E u

lemma nn (P : Report A ι) : 0 ≤ P.effect := sum_nonneg fun _ _ => P.pos _

lemma herm (P : Report A ι) : P.effectᴴ = P.effect :=
  (Matrix.nonneg_iff_posSemidef.mp P.nn).isHermitian.eq

lemma gram_le (P : Report A ι) : gram P.effect ≤ P.effect := by
  rw [Bridge.gram,P.herm]
  exact BridgeFiber.effect_sq_le P.nn P.bound

def vl (P : Report A ι) := (P.effect ⊗ₖ (1 : Op κ)) *ᵥ ψ

def vr (Q : Report B κ) := ((1 : Op ι) ⊗ₖ Q.effect) *ᵥ ψ

lemma cross (P : Report A ι) (Q : Report B κ) :
    ip (P.vl ψ) (Q.vr ψ) = pair ψ P.effect Q.effect := by
  rw [vl,vr,ip_adj,conjTranspose_kronecker,conjTranspose_one,P.herm,
    mulVec_mulVec,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rfl

lemma ip_l (P : Report A ι) : ip (P.vl ψ) ψ = pair ψ P.effect 1 := by
  rw [ip_sym]
  rfl

lemma ip_r (Q : Report B κ) : ip (Q.vr ψ) ψ = pair ψ 1 Q.effect := by
  rw [ip_sym]
  rfl

lemma vl_bound (P : Report A ι) : N₂ (P.vl ψ) ≤ ip (P.vl ψ) ψ := by
  rw [P.ip_l,vl,sq_factor,show gram (1 : Op κ) = 1 by simp [Bridge.gram]]
  exact pair_le_l _ P.gram_le zero_le_one

lemma vr_bound (Q : Report B κ) : N₂ (Q.vr ψ) ≤ ip (Q.vr ψ) ψ := by
  rw [Q.ip_r,vr,sq_factor,show gram (1 : Op ι) = 1 by simp [Bridge.gram]]
  exact pair_le_r _ zero_le_one Q.gram_le
end Report
variable {W : Type} [Fintype W] [Nonempty W]
  (P : Addr W → Report A ι) (Q : Addr W → Report B κ)

def success := ((U (Addr W)).E (fun i => pair ψ (P i).effect 1) +
                (U (Addr W)).E (fun i => pair ψ 1 (Q i).effect))/2

def both := (edges W).E (fun z => pair ψ (P z.1).effect (Q z.2).effect)

def imbalance := diff (fun i => (P i).vl ψ) (fun j => (Q j).vr ψ)

theorem effect_test (t : ℝ) :
    (2*t-1/128)*success ψ P Q - t^2*N₂ ψ - imbalance ψ P Q ≤
      (1-1/128)*both ψ P Q := by
  simpa only [sideScore,jointScore,Report.ip_l,Report.ip_r,Report.cross] using
    color_test ψ _ _ t (fun i => (P i).vl_bound ψ) (fun i => (Q i).vr_bound ψ)

end MIPStar.GapFormal.HalfGap
end

/-! Omit local overflow and read off a legal record on every retained outcome. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Report
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 900000
variable {ι κ A B R T : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype R] [Fintype T]
    (ψ : ι × κ → ℂ) (P : Report A ι) (Q : Report B κ)

def retain (P : Report A ι) (ok : Prop) (f : A → R) : Report R ι where
  E i := if ok then group P.E f i else 0
  pos i := by split; exact group_pos P.pos f i; exact le_rfl
  bound := by
    by_cases h : ok
    · simp only [if_pos h,group_sum]; exact P.bound
    · simp [h]

lemma effect_keep (ok : Prop) (f : A → R) :
    (P.retain ok f).effect = if ok then P.effect else 0 := by
  by_cases h : ok <;> simp [retain,effect,h,group_sum]

lemma keep_le (ok : Prop) (f : A → R) : (P.retain ok f).effect ≤ P.effect := by
  rw [effect_keep]
  split <;> first | exact le_rfl | exact P.nn

private lemma commute (w : R → T → A → B → ℝ) :
    (∑ i, ∑ j, ∑ u, ∑ v, w i j u v) = ∑ u, ∑ v, ∑ i, ∑ j, w i j u v := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s:=univ) (t:=univ) (f:=fun i : R × T => fun j : A × B =>
      w i.1 i.2 j.1 j.2))

lemma grouped (f : A → R) (g : B → T) (k : R → T → ℝ) :
    (∑ i, ∑ j, k i j * pair ψ (group P.E f i) (group Q.E g j)) =
      ∑ u, ∑ v, k (f u) (g v) * pair ψ (P.E u) (Q.E v) := by
  simp only [group_pair,Finset.mul_sum]
  rw [commute]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp [ite_and]

lemma retained (p q : Prop) (f : A → R) (g : B → T) (k : R → T → ℝ) :
    (∑ i, ∑ j, k i j * pair ψ ((P.retain p f).E i) ((Q.retain q g).E j)) =
      if p ∧ q then ∑ u, ∑ v, k (f u) (g v) * pair ψ (P.E u) (Q.E v) else 0 := by
  by_cases h : p
  · by_cases t : q
    · simp only [retain,if_pos h,if_pos t,if_pos (And.intro h t)]
      exact grouped ψ P Q f g k
    · simp [retain,t,pair]
  · simp [retain,h,pair]

end MIPStar.GapFormal.HalfGap.Report
end

/-! Average the hyperplane estimate over the actual ordered-edge law. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Power Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {ι κ W A B : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype W] [Nonempty W]
    (ψ : ι × κ → ℂ) (P : Addr W → Report A ι) (Q : Addr W → Report B κ)

def payoff (f : Addr W → Addr W → A → B → ℝ) :=
  (edges W).E fun z => ∑ u, ∑ v, f z.1 z.2 u v*pair ψ ((P z.1).E u) ((Q z.2).E v)

lemma payoff_one : payoff ψ P Q (fun _ _ _ _ => 1) = both ψ P Q := by
  simp only [payoff,one_mul,← pair_sum_r,← pair_sum_l,both,Report.effect]

lemma mid_eq :
    (edges W).E (fun z => (pair ψ (P z.1).effect 1+pair ψ 1 (Q z.2).effect)/2) =
      success ψ P Q :=
  edges_mid W (fun i => pair ψ (P i).effect 1) (fun i => pair ψ 1 (Q i).effect)

def Screen (V : Addr W → Addr W → A → A → Bool) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ψ : ι × κ → ℂ) (P : Addr W → Report A ι) (Q : Addr W → Report A κ),
    both ψ P Q ≤ 0.002249*success ψ P Q +
      1.015863*payoff ψ P Q (fun i j u v => if V i j u v then 0 else 1)

lemma loss_eq (V : Addr W → Addr W → A → B → Bool) :
    payoff ψ P Q (fun i j u v => if V i j u v then 0 else 1) =
      both ψ P Q - payoff ψ P Q (fun i j u v => if V i j u v then 1 else 0) := by
  rw [← payoff_one]
  unfold payoff
  rw [← Draw.sub]
  apply Draw.cong
  intro z
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split <;> ring
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {X : Type}
  [Fintype X] [Nonempty X] [Nonempty A] (d : Projection F F X) (a : Layout F)
  {G : Game X X A A}

theorem screen (q : Fintype.card F = 128)
    (g : Free G) (cmp : Comparison G) (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1-0.38562/5218.376) :
    Screen (matchesAll d a G) := by
  intro ι κ _ _ _ _ ψ P Q
  rw [loss_eq,← mid_eq,← payoff_one]
  simp only [payoff,edges_eq,← Draw.scale,← Draw.sub,← Draw.add]
  apply off_mono
  intro c b ne
  let S : Play (Quad F) (Quad F) (Area F) A A ι κ :=
    ⟨ψ,fun i => P (c,i),fun j => Q (b,j)⟩
  have e := words d a S q ne g cmp ht hq
  have k := complete_le d a S (G:=G) (c:=c) (b:=b)
  refine e.trans ?_
  simp only [Draw.add,Draw.scale,Draw.sub,div_eq_mul_inv,Draw.scale',Draw.const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left k _) (by norm_num))

end MIPStar.GapFormal.HalfGap
end

/-! Joint and single-side mass left after omitting overflow. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
local notation "N₂" => BridgeJoin.sq
variable {ι κ W A B R : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype R] [Fintype W] [Nonempty W]
    (ψ : ι × κ → ℂ) (P : Addr W → Report A ι) (Q : Addr W → Report B κ)
    (ok : Addr W → Prop) (f : Addr W → A → R) (g : Addr W → B → R)

def keep (P : Addr W → Report A ι) (ok : Addr W → Prop) (f : Addr W → A → R) :=
  fun x => (P x).retain (ok x) (f x)

def pastLimit (ok : Addr W → Prop) (x : Addr W) : ℝ := if ok x then 0 else 1

def Rare (ok : Addr W → Prop) : Prop := 2*(U (Addr W)).E (pastLimit ok) ≤ 0.000102703

lemma keep_single : success ψ (keep P ok f) (keep Q ok g) ≤ success ψ P Q := by
  unfold success
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact add_le_add
    (Draw.mono _ fun i => pair_le_l ψ ((P i).keep_le _ _) zero_le_one)
    (Draw.mono _ fun i => pair_le_r ψ zero_le_one ((Q i).keep_le _ _))

omit [Fintype W] [Nonempty W] in
lemma keep_local (x y : Addr W) :
    pair ψ (P x).effect (Q y).effect ≤
      pair ψ (keep P ok f x).effect (keep Q ok g y).effect +
        (pastLimit ok x+pastLimit ok y)*N₂ ψ := by
  have ub : pair ψ (P x).effect (Q y).effect ≤ N₂ ψ :=
    (pair_le_l ψ (P x).bound (Q y).nn).trans
      ((pair_le_r ψ zero_le_one (Q y).bound).trans_eq (pair_one ψ))
  have nn := pair_nn ψ (keep P ok f x).nn (keep Q ok g y).nn
  by_cases a : ok x
  · by_cases b : ok y
    · simp [pastLimit,a,b,keep,Report.effect_keep]
    · simp only [pastLimit,if_pos a,if_neg b,zero_add,one_mul]
      exact ub.trans (le_add_of_nonneg_left nn)
  · by_cases b : ok y
    · simp only [pastLimit,if_neg a,if_pos b,add_zero,one_mul]
      exact ub.trans (le_add_of_nonneg_left nn)
    · simp only [pastLimit,if_neg a,if_neg b]
      linarith only [ub,nn,sq_nonnegative ψ]

lemma leak (h : Rare ok) :
    both ψ P Q ≤ both ψ (keep P ok f) (keep Q ok g) + 0.000102703*N₂ ψ := by
  unfold both
  have l := (edges W).mono (f:=fun z => pair ψ (P z.1).effect (Q z.2).effect)
    (g:=fun z => pair ψ (keep P ok f z.1).effect (keep Q ok g z.2).effect +
      (pastLimit ok z.1+pastLimit ok z.2)*N₂ ψ) (fun z => keep_local ψ P Q ok f g z.1 z.2)
  rw [Draw.add,Draw.scale',Draw.add,edges_left,edges_right,← two_mul] at l
  exact l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonnegative ψ)))

end MIPStar.GapFormal.HalfGap
end
