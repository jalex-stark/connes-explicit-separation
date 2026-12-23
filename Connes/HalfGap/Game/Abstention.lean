import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Support
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.WideCoarse

/-! The abstention bound for arbitrary decoded labels. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
variable {ι κ W A B R : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype R] [Fintype W] [Nonempty W]
    (ψ : ι × κ → ℂ) (P : Addr W → Report A ι) (Q : Addr W → Report B κ)
    (ok : Addr W → Prop) (f : Addr W → A → R) (g : Addr W → B → R)
    {V : Addr W → Addr W → R → R → Bool}
    {miss : Addr W → Addr W → A → B → ℝ}

structure Catches (ok : Addr W → Prop) (f : Addr W → A → R) (g : Addr W → B → R)
    (V : Addr W → Addr W → R → R → Bool)
    (miss : Addr W → Addr W → A → B → ℝ) : Prop where
  nn : ∀ i j u v, 0 ≤ miss i j u v
  hit : ∀ i j, i.1 ≠ j.1 → ok i → ok j → ∀ u v,
    V i j (f i u) (g j v) ≠ true → 1-0.0012058 ≤ miss i j u v

lemma catch_pay (t : Catches ok f g V miss) :
    (1-0.0012058)*payoff ψ (keep P ok f) (keep Q ok g)
      (fun i j u v => if V i j u v then 0 else 1) ≤ payoff ψ P Q miss := by
  rw [payoff,payoff,← Draw.scale]
  apply edges_mono
  intro x y ne
  dsimp only [keep]
  rw [Report.retained]
  split
  next h =>
    simp only [Finset.mul_sum]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pair_nn _ ((P x).pos _) ((Q y).pos _))
    split
    · rw [mul_zero]; exact t.nn _ _ _ _
    next e => rw [mul_one]; exact t.hit _ _ ne h.1 h.2 _ _ e
  · rw [mul_zero]
    exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (t.nn _ _ _ _) (pair_nn _ ((P x).pos _) ((Q y).pos _))

theorem abstention (r : Rare ok) (s : Screen V) (t : Catches ok f g V miss) :
    both ψ P Q ≤ 0.000102703*N₂ ψ+0.002249*success ψ P Q +
      1.015863*(payoff ψ P Q miss/(1-0.0012058)) := by
  have l := s ι κ ψ (keep P ok f) (keep Q ok g)
  have h := catch_pay ψ P Q ok f g t
  have k := (le_div_iff₀ (show 0 < (1:ℝ)-0.0012058 by norm_num)).mpr
    ((mul_comm _ _).le.trans h)
  linarith only [l,k,keep_single ψ P Q ok f g,leak ψ P Q ok f g r]

theorem colored (r : Rare ok) (s : Screen V) (t : Catches ok f g V miss)
    (τ : ℝ) {c z : ℝ}
    (debit : 215024335/213076096*payoff ψ P Q miss ≤ c*success ψ P Q+z) :
    let a := 2*τ-1/128-(1-1/128)*0.002249-c
    (a-τ^2-(1-1/128)*0.000102703)*N₂ ψ ≤
      a*(N₂ ψ-success ψ P Q)+imbalance ψ P Q+z := by
  exact Connes.Dinur.HalfGap.color (by ring) (effect_test ψ P Q τ)
    (abstention ψ P Q ok f g r s t) (c:=c) (by
      refine le_trans ?_ debit
      apply le_of_eq
      norm_num
      ring) rfl

end MIPStar.GapFormal.HalfGap
end

/-! Resolve the differing labels on the successful decoder components. -/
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
variable (hk : H.Across K)
include hk

omit [DecidableEq ι] in
lemma symm : H.miss K = K.miss H := by
  rw [Stack.miss,Stack.miss,Stack.live,Stack.live,hk.both,
    Stack.paired,Stack.paired]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ => hk i i)

omit [DecidableEq ι] hk in
lemma support : H.S * H.miss K = H.miss K := by
  rw [Stack.miss,Stack.live,Stack.paired,Matrix.mul_sub,← Matrix.mul_assoc,H.total.sq,
    Matrix.mul_sum]
  simp only [← Matrix.mul_assoc,H.one]

omit [DecidableEq ι] hk in
lemma select (i : A) :
    H.E i*H.miss K = H.E i*K.S-H.E i*K.E i := by
  rw [Stack.miss,Stack.live,Stack.paired,Matrix.mul_sub,← Matrix.mul_assoc,H.one',
    Matrix.mul_sum,sum_eq_single i]
  · rw [← Matrix.mul_assoc,(H.orth i).sq]
  · intro j _ e
    rw [← Matrix.mul_assoc,H.disjoint i j (Ne.symm e),Matrix.zero_mul]
  · simp

lemma right_select (i : A) :
    K.E i*H.miss K = H.S*K.E i-H.E i*K.E i := by
  rw [symm hk,select,hk i i,hk.symm.lump]

lemma annihilate (i : A) : H.E i*(K.E i*H.miss K) = 0 := by
  rw [right_select hk,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    H.one',(H.orth i).sq,sub_self]

lemma inside (i : A) : H.S*(K.E i*H.miss K) = K.E i*H.miss K := by
  rw [← Matrix.mul_assoc,← hk.symm.lump,Matrix.mul_assoc,support]

lemma difference (i : A) :
    H.delta K x x i = H.E i *ᵥ (H.miss K *ᵥ x)-K.E i *ᵥ (H.miss K *ᵥ x) := by
  rw [mulVec_mulVec,mulVec_mulVec,select,right_select hk,
    sub_mulVec,sub_mulVec,Stack.delta]
  abel

lemma opposite (i : A) : K.delta H x x i = -H.delta K x x i := by
  rw [difference x hk.symm,difference x hk,symm hk,neg_sub]

lemma isolate (hr : H.Across R) (i : A) :
    RI (K.E i *ᵥ (H.miss K *ᵥ x)) (R.E i *ᵥ v) =
      RI (K.E i *ᵥ (H.miss K *ᵥ x)) (R.E i *ᵥ (H.miss R *ᵥ v)) := by
  rw [mulVec_mulVec,mulVec_mulVec,right_select hr,sub_mulVec,ip_sub_r]
  have w : (H.S*R.E i) *ᵥ v = H.S *ᵥ (R.E i *ᵥ v) := (mulVec_mulVec ..).symm
  have z : (H.E i*R.E i) *ᵥ v = H.E i *ᵥ (R.E i *ᵥ v) := (mulVec_mulVec ..).symm
  rw [w,z,ip_adj' H.S,H.total.star,mulVec_mulVec x H.S,inside hk,ip_adj' (H.E i),
    (H.orth i).star,mulVec_mulVec x (H.E i),annihilate hk,zero_mulVec]
  simp [BridgeWalsh.ip]
end MIPStar.GapFormal.HalfGap.Sector
end

/-! The part on the matching decoder outcome is kept as a linear term. -/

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

/-- Tested part of the middle comparison, before subtracting the opposite end. -/
def middle (H K R : Stack A ι) (x v : ι → ℂ) :=
  ∑ i, RI (H.delta K x x i) (R.E i *ᵥ v)
variable (hk : H.Across K) (hr : H.Across R) (hs : R.S = 1)
local notation "Y" => H.miss K *ᵥ x
local notation "U" => H.miss R *ᵥ v
include hk hr hs

lemma linear :
    N₂ Y = RI Y (U+(x-v)) +
      (∑ i, RI (K.E i *ᵥ Y) (R.E i *ᵥ U)) + middle H K R x v := by
  have b : (∑ i, RI (H.E i *ᵥ Y) (R.E i *ᵥ v)) = RI Y v - RI Y U := by
    have hi (i : A) : RI (H.E i *ᵥ Y) (R.E i *ᵥ v) = RI Y ((H.E i*R.E i) *ᵥ v) := by
      rw [ip_adj,(H.orth i).star,mulVec_mulVec]
    simp only [hi,← ip_sum_r,← sum_mulVec]
    have hy : RI Y (H.S *ᵥ v) = RI Y v := by
      rw [ip_adj',H.total.star,mulVec_mulVec,support]
    rw [show H.miss R = H.live R-H.paired R from rfl,Stack.live,hs,
      Matrix.mul_one,sub_mulVec,ip_sub_r,hy]
    simp only [Stack.paired,sub_sub_cancel]
  have z : RI Y x = N₂ Y := (ip_sym _ _).trans (hk.mismatch.energy _).symm
  unfold middle
  simp only [difference x hk,ip_sub_l,sum_sub_distrib]
  rw [b,ip_add_r,ip_sub_r,z]
  have e := sum_congr (s₁:=univ) rfl fun i _ => isolate x v hk hr i
  rw [e]
  ring

omit [DecidableEq ι] hk hr hs in
lemma residual :
    (∑ i, RI (K.E i *ᵥ Y) (R.E i *ᵥ U)) ≤ √(N₂ Y)*√(N₂ U) := by
  refine le_trans (sum_cs (fun i => sq_nonnegative (K.E i *ᵥ Y))
    (fun i => sq_nonnegative (R.E i *ᵥ U)) (fun i => ?_)) ?_
  · have b := le_sqrt_of_sq_le (cauchy (K.E i *ᵥ Y) (R.E i *ᵥ U))
    rwa [sqrt_mul (sq_nonnegative _)] at b
  · exact mul_le_mul (sqrt_le_sqrt (K.contraction _)) (sqrt_le_sqrt (R.contraction _))
      (sqrt_nonneg _) (sqrt_nonneg _)

theorem tested :
    N₂ Y ≤ RI Y (U+(x-v))+√(N₂ Y)*√(N₂ U)+middle H K R x v := by
  exact (linear x v hk hr hs).trans_le
    (add_le_add_left (add_le_add_right (residual (H:=H) (K:=K) (R:=R) x v) _) _)
end MIPStar.GapFormal.HalfGap.Sector
end

/-! The two linear middle terms charge a single distance of full measurements. -/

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

omit [DecidableEq ι] in
lemma young (h : ℝ) {b : ℝ} (hb : 0 < b) :
    h*RI x v ≤ h^2*b/4*N₂ x + (1/b)*N₂ v := by
  have a := sq_nonnegative ((h*b) • x - (2:ℝ) • v)
  rw [sq_sub,sq_scale,sq_scale,ip_smul_l,ip_smul_r] at a
  field_simp
  linarith only [a]

lemma split (h : ℝ) {b : ℝ} (hb : 0 < b) :
    h*RI x v ≤ b*N₂ v + h^2/(4*b)*N₂ x := by
  have a := young x v h (inv_pos.mpr hb)
  rw [one_div,inv_inv] at a
  rw [add_comm]
  convert a using 3
  ring

lemma coupled (hk : H.Across K) (hs : R.S = 1) (ht : B.S = 1)
    (w : ι → ℂ) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    h*(middle H K R x v+middle K H B x w) ≤
      2*(h^2*b/4*N₂ (H.miss K *ᵥ x)) + (1/b)*R.dist B v w := by
  have e (i : A) : RI (H.delta K x x i) (R.E i *ᵥ v) +
      RI (K.delta H x x i) (B.E i *ᵥ w) =
      RI (H.delta K x x i) (R.delta B v w i) := by
    rw [opposite x hk]
    simp only [Stack.delta,hs,ht,Matrix.one_mul,Matrix.mul_one,ip_sub_r]
    simp [BridgeWalsh.ip,sub_eq_add_neg]
  have u := sum_le_sum (s:=univ) fun i _ =>
    young (H.delta K x x i) (R.delta B v w i) h hb
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at u
  have z : ∑ i, N₂ (H.delta K x x i) = 2*N₂ (H.miss K *ᵥ x) := hk.same x
  rw [z] at u
  unfold middle
  rw [← sum_add_distrib]
  simp only [e]
  rw [show R.dist B v w = ∑ i, N₂ (R.delta B v w i) from rfl]
  linarith only [u]

end MIPStar.GapFormal.HalfGap.Sector
end

/-! Complete the response and center squares while retaining the common mean. -/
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

def weight : ℝ := 215024335/213076096

/-- Remainder budget for one orientation. The reciprocal penalty d pays the initial claim,
and b sets the coefficient of the distance between full measurements. -/
structure Rate (h μ t a b d c u l : ℝ) : Prop where
  mult : 0 < h
  shift : 0 < μ
  funds : 0 < b
  first : 0 < u
  second : 0 < l
  price : 1/u+1/l+(h*a+h^2*a^2/(4*μ)) ≤ d
  test : let m := 1+h*a/(2*μ)
         let p := a+h*a*t/(2*μ)
         h^2*((m^2-2*m*p)*u+l+b+(1-2*t)/μ) ≤ 4*(h-weight)
  cost : h^2*(a+h*a*t/(2*μ))^2*u ≤ 4*c
variable {h μ t a b d c u l : ℝ} (y s r z : ι → ℂ)
local notation "m" => (1+h*a/(2*μ))
local notation "p" => (a+h*a*t/(2*μ))

omit [DecidableEq ι] in
lemma square (h₁ : RI y x = N₂ y) (h₂ : RI x r = RI s r) :
    N₂ (y+a • r-t • x) =
      (1-2*t)*N₂ y+t^2*N₂ x+2*a*RI (y-t • s) r+a^2*N₂ r := by
  rw [sq_sub,sq_plus,ip_smul_r,ip_add_l,ip_smul_l,ip_smul_r,ip_smul_r,h₁,ip_sym r x,
    h₂,ip_sub_l,ip_smul_l,sq_scale,sq_scale]
  ring

lemma shift (hm : 0 < μ)
    (hx : RI s r = N₂ r+RI z r)
    (h₁ : RI y x = N₂ y) (h₂ : RI x r = RI s r) :
    h*RI y (r+z) ≤ μ*N₂ z+h*t*RI x z+
      h*RI (m • y-p • s) r+(h*a+h^2*a^2/(4*μ))*N₂ r+
      h^2/(4*μ)*((1-2*t)*N₂ y+t^2*N₂ x) := by
  have e := split (y+a • r-t • x) z h hm
  rw [square x y s r h₁ h₂,ip_sub_l,ip_add_l,ip_smul_l,ip_smul_l,ip_sym r z,
    ip_sub_l,ip_smul_l] at e
  rw [ip_add_r,ip_sub_l,ip_smul_l,ip_smul_l]
  have f := congrArg (fun w : ℝ => h*a*w) hx
  dsimp only at f
  field_simp at e ⊢
  linarith only [e,congrArg (fun w : ℝ => 4*μ*w) f]

lemma Rate.one (q : Rate h μ t a b d c u l) {j : ℝ}
    (hx : RI s r = N₂ r+RI z r)
    (h₁ : RI y x = N₂ y) (h₂ : RI x r = RI s r)
    (h₃ : RI y s = N₂ y)
    (hb : N₂ y ≤ RI y (r+z)+√(N₂ y)*√(N₂ r)+j) :
    weight*N₂ y + h^2*b/4*N₂ y ≤ c*N₂ s + d*N₂ r +
      μ*N₂ z+h^2*t^2/(4*μ)*N₂ x+h*t*RI x z+h*j := by
  have w := Sector.shift x y s r z (a:=a) (t:=t) (h:=h) q.shift hx h₁ h₂
  have f := young (m • y-p • s) r h q.first
  rw [sq_sub,sq_scale,sq_scale,ip_smul_l,ip_smul_r,h₃] at f
  have e := Connes.Dinur.Ridge.split h (√(N₂ y)) (√(N₂ r)) q.second
  rw [sq_sqrt (sq_nonnegative _),sq_sqrt (sq_nonnegative _)] at e
  have k : h^2*((m^2-2*m*p)*u+l+b+(1-2*t)/μ) ≤ 4*(h-weight) := q.test
  have kp := q.price
  simp only [div_eq_mul_inv _ μ,div_eq_mul_inv _ (4*μ),
    show (4*μ)⁻¹ = 1/4*μ⁻¹ by ring] at k w kp ⊢
  linarith only [w,f,e,mul_le_mul_of_nonneg_left hb q.mult.le,
    mul_le_mul_of_nonneg_right kp (sq_nonnegative r),
    mul_le_mul_of_nonneg_right q.cost (sq_nonnegative s),
    mul_le_mul_of_nonneg_right k (sq_nonnegative y)]
end MIPStar.GapFormal.HalfGap.Sector
end

/-! Pay both initial discrepancies with one comparison of the two full readouts. -/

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
variable {h μ t a b d c u l : ℝ} (q : Rate h μ t a b d c u l)
local notation "Y" => H.miss K *ᵥ x
local notation "U" => H.miss R *ᵥ v

lemma endpoint_support :
    RI (H.S *ᵥ x) Y = RI x Y := by
  rw [ip_adj,H.total.star,mulVec_mulVec,support]
include q

theorem Rate.endpoint (hk : H.Across K) (hr : H.Across R) (hs : R.S = 1) :
    weight*N₂ Y + h^2*b/4*N₂ Y ≤
      c*N₂ (H.S *ᵥ x) + d*N₂ U + μ*N₂ (x-v)+
      h^2*t^2/(4*μ)*N₂ x+h*t*RI x (x-v)+h*middle H K R x v := by
  refine q.one x Y (H.S *ᵥ x) U (x-v) ?_ ?_ ?_ ?_ (tested x v hk hr hs)
  · rw [ip_adj,H.total.star,mulVec_mulVec,support,ip_sub_l,hr.mismatch.energy]
    ring
  · rw [ip_sym,hk.mismatch.energy]
  · rw [ip_adj,H.total.star,mulVec_mulVec,support]
  · rw [ip_sym,endpoint_support (H:=H) (K:=K) x,hk.mismatch.energy]

theorem Rate.pair (hk : H.Across K) (hr : H.Across R) (hs : R.S = 1)
    (hb : K.Across B) (ht : B.S = 1) (w : ι → ℂ) :
    weight*N₂ Y ≤ c*((N₂ (H.S *ᵥ x)+N₂ (K.S *ᵥ x))/2) +
      d*((N₂ U+N₂ (K.miss B *ᵥ w))/2) +
      μ*((N₂ (x-v)+N₂ (x-w))/2)+h^2*t^2/(4*μ)*N₂ x+
      h*t*((RI x (x-v)+RI x (x-w))/2)+(1/b)*(R.dist B v w/2) := by
  have e := q.endpoint x w hk.symm hb ht
  rw [← symm hk] at e
  linarith only [e,q.endpoint x v hk hr hs,coupled x v hk hs ht w h q.funds]

end MIPStar.GapFormal.HalfGap.Sector
end

/-! Bound the distance between the full readouts by the single inspected B bill. -/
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
open ScalePrice Stack HS.Fine

structure CrossBudget (price : J → Penalty) (k T : ℝ) : Prop extends Basics price where
  pos : 0 < k
  low : sep ≤ 2*T
  support : Support (k/2) (2*T)
  pay : Funds price 1 (1/(k/2*(2*T)-1)) (2*T)

namespace CrossBudget
variable (b : CrossBudget price k T)
include b

lemma covers {d i D : ℝ} (hd : 0 ≤ d) (u : Cost price d i D) :
    d+max 1 (1/(k/2*(2*T)-1))*i ≤ 2*T*D := by
  rcases le_total 1 (1/(k/2*(2*T)-1)) with h|h
  · rw [max_eq_right h,← one_mul d]
    exact b.pay.use u hd
  · rw [max_eq_left h,← one_mul d]
    exact (b.dist.use u hd).trans (mul_le_mul_of_nonneg_right b.low (hd.trans u.full))
variable {X Y A B L : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Fintype L] [DecidableEq L] {G : Game X Y A B}
  (S : Exposure G price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)

theorem dual_bound (h : ∀ u v, G.V x y u v = true → f u = g v) :
    dual S x y f g / 2 ≤ T*localBill k S x y := by
  have ha := b.support
  let P := S.P x
  let Q := S.Q y
  let R := P.cut ⊗ₖ (1 : Op κ)
  let K := (1 : Op ι) ⊗ₖ Q.cut
  let j := fun u v => decide (f u ≠ g v)
  have hp : Orth R := Orth.tensor ⟨P.hermitian,P.twice⟩ Orth.identity
  have hq : Orth K := Orth.tensor Orth.identity ⟨Q.hermitian,Q.twice⟩
  have rk : R*K = S.both x y := by
    simp only [R,K,P,Q,Exposure.both,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have kr : K*R = S.both x y := by
    simp only [R,K,P,Q,Exposure.both,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hz : (R*K) *ᵥ S.z x y = S.z x y := by rw [rk]; exact S.fix_z ..
  have e := separate_blocks hp hq (rk.trans kr.symm) (losing_orth P Q j)
    (left_cut_comm P Q j) (right_cut_comm P Q j) hz (S.fix_u x) (S.fix_v y) ha.positive
  rw [rk,Support.inverse] at e
  have h₁ : N₂ (losing P Q j *ᵥ S.z x y) ≤ Signal.loss S x y :=
    restrict_event (good:=G.V x y) P Q j (fun u v hv => by simp [j,h u v hv]) _
  have h₂ := b.covers (add_nonneg (sq_nonnegative _) (sq_nonnegative _))
    (S.cost x y)
  rw [dual_blocks,localBill]
  unfold j P Q at e h₁
  unfold Exposure.both at e
  linarith only [e,h₂,mul_le_mul_of_nonneg_left h₁ (zero_lt_one.trans ha.pos).le]
end CrossBudget
end MIPStar.GapFormal.HalfGap
end

/-! Successful first claims form the abstaining colored-edge test. -/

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
local notation "U" => Draw.uniform

/-- Read the decoder on its successful outcomes, and abstain everywhere else. -/
def marked (M : Addr W → Projectors L ι) (s : L → Bool) (x : Addr W) :
    HalfGap.Report L ι where
  E l := if s l then (M x).E l else 0
  pos l := by split; exact (M x).pos l; exact le_rfl
  bound := HS.proj_le (HS.choose_orth (M x) s)
variable (ψ : ι × κ → ℂ) (i : Pair (Addr W)) (r z : Packet F)

def clash (x y : Addr W) (l m : L) : ℝ :=
  (U Weight).E fun w =>
    if b.start (x,y,w) l = b.start (y,x,w) m then 0 else 1

def costEdge :=
  ∑ l, ∑ m, (if b.start i l = b.start (back i) m then (0:ℝ) else 1)*
    pair ψ ((marked P b.ok (front i)).E l) ((marked Q b.ok (front (back i))).E m)

lemma cost_mean :
    (sample W).E (costEdge P Q b ψ) =
      payoff ψ (marked P b.ok) (marked Q b.ok) (clash b) := by
  rw [sample_E,payoff]
  simp only [costEdge,clash,front,back,Draw.sum,Draw.scale']

omit [Fintype W] [Nonempty W] in
lemma marked_energy (f : L → Mark F) :
    N₂ ((predict (P (front i)) b.ok f).onLeft.S *ᵥ ψ) =
      pair ψ (marked P b.ok (front i)).effect 1 := by
  rw [(predict (P (front i)) b.ok f).onLeft.total.energy,left_S,predict_sum]
  rfl

omit [Fintype W] [Nonempty W] in
lemma marked_right (g : L → Mark F) :
    N₂ ((predict (Q (front (back i))) b.ok g).onRight.S *ᵥ ψ) =
      pair ψ 1 (marked Q b.ok (front (back i))).effect := by
  rw [(predict (Q (front (back i))) b.ok g).onRight.total.energy,right_S,predict_sum]
  rfl

omit [Fintype W] [Nonempty W] in
lemma cost_event :
    N₂ (mismatch (P (front i)) (Q (front (back i))) b.ok b.ok
      (b.truth i r 0) (b.truth (back i) z 0) *ᵥ ψ) = costEdge P Q b ψ i := by
  rw [mismatch_event,event,costEdge]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  by_cases a : b.ok l <;> by_cases t : b.ok m <;>
    by_cases h : b.start i l = b.start (back i) m <;>
    simp [disagree,marked,a,t,b.first_truth,h,pair]
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Use only the inspected comparison of first claims, in its original orientation. -/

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

def goodEdge (i : Pair (Addr W)) :=
  (pair ψ (marked P b.ok (front i)).effect 1+
    pair ψ 1 (marked Q b.ok (front (back i))).effect)/2

omit [DecidableEq F] in
lemma good_mean : (sample W).E (goodEdge P Q b ψ) =
    success ψ (marked P b.ok) (marked Q b.ok) := by
  rw [sample_E]
  simp only [goodEdge,front,back,Draw.const]
  exact mid_eq ..
variable (i : Pair (Addr W)) (s z : Packet F)

include w in
lemma dual_fee :
    Stack.dual S (full (back i) z) (full i s)
      (e.tell (back i) z 0) (e.tell i s 0)/2 ≤
      T*localBill k S (full (back i) z) (full i s) := by
  apply w.dual_bound
  intro a b h
  simp only [tell,Boundary.from_start,e.compare_initial h]
local notation "v₁" => S.v (full i s)
local notation "u₂" => S.u (full (back i) z)

include r w in
theorem initial_fee :
    Sector.weight*costEdge P Q b ψ i ≤ c*goodEdge P Q b ψ i+
      d*(((routeR S P b i s).bad 0+(routeL S Q b (back i) z).bad 0)/2)+
      μ*((N₂ (ψ-v₁)+N₂ (ψ-u₂))/2)+h^2*t^2/(4*μ)*N₂ ψ+
      h*t*((RI ψ (ψ-v₁)+RI ψ (ψ-u₂))/2)+
      (1/p)*(T*localBill k S (full (back i) z) (full i s)) := by
  let H := predict (P (front i)) b.ok (b.truth i s 0)
  let K := predict (Q (front (back i))) b.ok (b.truth (back i) z 0)
  let R := readR (ι:=ι) (S.Q (full i s)) (e.tell i s 0)
  let B := readL (κ:=κ) (S.P (full (back i) z)) (e.tell (back i) z 0)
  have eq := r.pair ψ v₁ (tensor_across H K)
    (R:=R) (B:=B) (tensor_across _ _) (readR_S ..)
    (tensor_across _ _).symm (readL_S ..) u₂
  rw [dist_symm R B v₁ u₂ (reads _ _ _ _).symm, Sector.symm
    (show K.onRight.Across B from (tensor_across _ _).symm)] at eq
  apply le_trans _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (dual_fee S w i s z) (one_div_pos.mpr r.funds).le))
  rw [← cost_event P Q b ψ i s z,goodEdge,
    ← marked_energy P b ψ i (b.truth i s 0),← marked_right Q b ψ i (b.truth (back i) z 0)]
  simp only [routeL,routeR,Route.measured,HS.fail_left,HS.fail_right,
    Stack.mismatch,all_labels]
  exact eq

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end
