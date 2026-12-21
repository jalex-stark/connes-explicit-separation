import Connes.GapFormal.WordTransfer
import Connes.GapFormal.EnergyPrice

/-! Dinur/paper/costbatch.tex, principal survival. Account for
all the lost mass in the initial state, averaged over orientations (sec:ramp). -/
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

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

variable (j : ℕ)
local notation "Dⱼ" => (distance v (S₁) (S₂) j)
local notation "p₂" => (e.rawP M N v)

/-- Mean surviving mass after a fixed word length. -/
def volume :=
  (pair v (repeatL (S₁) j 1) 1 + pair v 1 (repeatL (S₂) j 1))/2

/-- Mass lost by that length. -/
def lost := N₂ v - volume v (e:=e) M N j

/-- Unused part of the linear upper bound on lost mass. -/
def slack := (j:ℝ)*p₂ - lost v (e:=e) M N j

/-- Loss at length one is the average input variance. -/
lemma loss_one : lost v (e:=e) M N 1 = vBar v e M N := by
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  simp only [lost,volume,repeatL,Function.iterate_one,L_one,pair_sub_l,pair_sub_r,
    pair_one,vBar,l,r]
  ring

/-- Bound the loss of a power of the joint agreement by length times point loss. -/
lemma K_cost :
    N₂ v - ip v (K (S₁) (S₂)^j *ᵥ v) ≤ (j:ℝ)*p₂ := by
  have a := to_forms (power_loss (K_pos (S₁) (S₂)) j) v
  rw [sub_mulVec,one_mulVec,ip_sub_r,ip_self,smul_mulVec,ip_smul_r] at a
  rw [← primary_score]
  exact a

/-- Half the unweighted word distance fits in the unused mass budget. -/
theorem distance_cap : Dⱼ 1 1/2 ≤ slack v (e:=e) M N j := by
  rw [slack,lost,volume,distance,crossTerm,map_one,map_one,Matrix.one_mul,Matrix.mul_one]
  linarith only [K_cost v (e:=e) M N j]

/-- The unused mass budget is nonnegative. -/
lemma slack_nn : 0 ≤ slack v (e:=e) M N j :=
  le_trans (div_nonneg (distance_nn v (S₁) (S₂) j zero_le_one zero_le_one) (by norm_num))
    (distance_cap v M N j)

/-- Bound survival by the length-dependent slack and prediction cost. -/
theorem transfer_price (hj : 0 < j) :
    survived v m n j ≤
    (√(slack v (e:=e) M N j) + √((1+2*(j:ℝ))*err₂ v m n))^2 := by
  exact (word_transfer v m n j hj).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (sqrt_le_sqrt (distance_cap v M N j)) le_rfl) _)

end

/-! Dinur/paper/costbatch.tex and costscaleprice.tex. Rational
ceilings for the fixed 14.8-power decoder. Here H is twice the H in
the paper, corresponding to charging one shared squared discrepancy (sec:ramp). -/
section
open Fee Real

namespace Bill

/-- Weight in the sorted estimate. -/
def θ : ℝ := 49/100
/-- Rational coefficient used to charge successful labels. -/
def κ₀ : ℝ := 43356/100000
/-- Coefficient before the variance deduction. -/
def c₀ : ℝ := 99103/10000
/-- Multiplier in the integrated energy coefficient. -/
def mult : ℝ := 152049/100000
/-- Initial coefficient combining the two penalties. -/
def f₀ := β - 1 + lam/2
/-- Success coefficient after the rational estimate. -/
def F₀ := f₀ * κ₀
/-- Weighted success price. -/
def G₀ := θ * F₀
/-- Variance price after the geometric deduction. -/
def a₁ := c₀ - lam * Fee.d / 2
/-- Negative coefficient of the following variance term. -/
def b₁ := -lam/2
/-- Initial weight of the geometric law. -/
def w := 1 - α
/-- Price of variance at the initial step. -/
def q₁ := w*a₁
/-- Net variance coefficient in the geometric tail. -/
def u := a₁ + b₁/α
/-- Price assigned to the shared squared word discrepancy. -/
def H₀ : ℝ := 44059/10000
/-- Companion coefficient from the weighted square bound. -/
def z₀ := G₀*H₀/(H₀-G₀)

/-- The initial weight is positive. -/
lemma w_pos : 0 < w := sub_pos.mpr alpha_lt
/-- The adjusted variance price is positive. -/
lemma a_pos : 0 < a₁ := by norm_num [a₁,c₀,Fee.d,lam,β]
/-- The following variance term has negative coefficient. -/
lemma b_neg : b₁ < 0 := by norm_num [b₁,lam]
/-- The initial variance price is positive. -/
lemma q_pos : 0 < q₁ := mul_pos w_pos a_pos
/-- The weighted success price is positive. -/
lemma g_pos : 0 < G₀ := by norm_num [G₀,θ,F₀,f₀,κ₀,β,lam]
/-- The sorted weight is positive. -/
lemma θ_pos : 0 < θ := by norm_num [θ]
/-- The discrepancy price strictly exceeds the success price. -/
lemma hg : G₀ < H₀ := by norm_num [G₀,H₀,θ,F₀,f₀,κ₀,β,lam]
/-- The tail variance coefficient is positive. -/
lemma u_pos : 0 < u := by norm_num [u,a₁,b₁,c₀,α,ν,Fee.d,lam,β]
/-- The companion coefficient is positive. -/
lemma z_pos : 0 < z₀ :=
  div_pos (mul_pos g_pos (g_pos.trans hg)) (sub_pos.mpr hg)
/-- The initial variance price covers the success price. -/
lemma g_le : G₀ ≤ q₁ := by norm_num [G₀,θ,F₀,f₀,κ₀,q₁,w,α,ν,a₁,c₀,Fee.d,lam,β]
/-- Check the geometric comparison at the first step. -/
lemma head_le : α*(u+H₀) ≤ a₁ := by
  norm_num [u,H₀,a₁,b₁,c₀,α,ν,Fee.d,lam,β]
/-- Check the comparison on the remaining tail. -/
lemma tail_le : α*(u+H₀) ≤ u := by
  norm_num [u,H₀,a₁,b₁,c₀,α,ν,Fee.d,lam,β]
/-- Recover the negative variance coefficient when shifting the tail. -/
lemma unroll : α*u = α*a₁ + b₁ := by
  rw [u,mul_add,mul_div_cancel₀ _ alpha_pos.ne']
/-- The geometric weight times the mean length gives the discount. -/
lemma wait : (1-α)*Fee.d = α := by norm_num [α,ν,Fee.d,lam,β]

/-! Dinur/paper/costbatch.tex. A scalar comparison on the tail,
using the supremum of the excess over a proposed upper bound. -/

/-- Compare a bounded discounted tail with a majorant from length two onward (sec:ramp). -/
lemma comparison (V B : ℕ → ℝ) (M : ℝ) (h : ∀ j ≥ 2, V j ≤ M)
    (nn : ∀ j ≥ 2, 0 ≤ B j)
    (step : ∀ j ≥ 2, V j-B j ≤ α*(V (j+1)-B (j+1))) :
    ∀ j ≥ 2, V j ≤ B j := by
  let s := {x | ∃ j ≥ 2, x = V j-B j}
  have bdd : BddAbove s := by
    refine ⟨M,?_⟩
    rintro x ⟨j,hj,rfl⟩
    exact (sub_le_self _ (nn j hj)).trans (h _ hj)
  have a (j) (hj : 2 ≤ j) : V j-B j ≤ sSup s :=
    le_csSup bdd ⟨j,hj,rfl⟩
  have p : sSup s ≤ α*sSup s := by
    apply csSup_le (show s.Nonempty from ⟨_,2,le_rfl,rfl⟩)
    rintro x ⟨j,hj,rfl⟩
    exact (step j hj).trans (mul_le_mul_of_nonneg_left (a _ (by omega)) alpha_pos.le)
  have n : sSup s ≤ 0 := by
    by_contra! k
    exact (mul_lt_of_lt_one_left k alpha_lt).not_ge p
  exact fun j hj => sub_nonpos.mp ((a j hj).trans n)

/-- Separate the two root costs with the selected discrepancy price (sec:ramp). -/
theorem absorb {d e : ℝ} (p : 0 ≤ d) (q : 0 ≤ e) :
    G₀*(√d+√e)^2 ≤ H₀*d + z₀*e := by
  have h := sq_nonneg ((H₀-G₀)*√d-G₀*√e)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt p,sq_sqrt q] at h
  rw [add_sq,sq_sqrt p,sq_sqrt q,z₀,div_mul_eq_mul_div]
  rw [← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hg)]
  linarith only [h]

/-! The linear majorant of geometric
cost after removing the first length. The slack is charged once (sec:ramp). -/
section

/-- Affine majorant of the discounted cost at each length. -/
def bound (p l : ℝ) (D : ℕ → ℝ) (j : ℕ) :=
  u*p + w*(u+H₀)*D j + z₀*(1+2*((j:ℝ)+Fee.d))*l

variable {p l : ℝ} {D : ℕ → ℝ}

/-- The tail majorant is nonnegative. -/
lemma bound_pos (hp : 0 ≤ p) (hl : 0 ≤ l) (hd : ∀ j, 0 ≤ D j) (j : ℕ) :
    0 ≤ bound p l D j := by
  have a := u_pos
  have b := w_pos
  have c := g_pos.trans hg
  have d := z_pos
  have f := Fee.d_pos
  have e := hd j
  unfold bound
  positivity

/-- One discounted step preserves the proposed majorant. -/
lemma recurse (h : ∀ j, 0 ≤ D j) (j : ℕ) :
    w*(u*(p+D j-D (j+1)) + H₀*D j + z₀*(1+2*(j:ℝ))*l) +
      α*bound p l D (j+1) ≤ bound p l D j := by
  have e := mul_le_mul_of_nonneg_right tail_le (mul_nonneg w_pos.le (h (j+1)))
  have f := congrArg (fun x => z₀*l*x) wait
  simp only [bound,Nat.cast_add,Nat.cast_one,w] at e ⊢
  dsimp only at f
  linarith only [e,f]

/-- Apply the geometric comparison at length two. -/
theorem tail {C Z V : ℕ → ℝ} (M : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ l)
    (h : ∀ j, 0 ≤ D j) (cap : ∀ j, V j ≤ M)
    (g : ∀ j, V j = w*(u*C j + G₀*Z j) + α*V (j+1))
    (a : ∀ j, C j ≤ p+D j-D (j+1))
    (b : ∀ j ≥ 2, Z j ≤ (√(D j)+√((1+2*(j:ℝ))*l))^2) :
    V 2 ≤ bound p l D 2 := by
  refine comparison V _ M (fun j _ => cap j)
    (fun j _ => bound_pos hp hl h j) ?_ 2 le_rfl
  intro j hj
  have r := (mul_le_mul_of_nonneg_left (b j hj) g_pos.le).trans (absorb (h j) (by positivity))
  have e := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (a j) u_pos.le) r) w_pos.le
  linarith only [g j,e,recurse (p:=p) (l:=l) h j]

end

/-! Dinur/paper/costbatch.tex, positive lengths. Charge the initial
length separately. The remaining term q₁ v will pay the fluctuation input (sec:ramp). -/

/-- Price including the separately charged first length. -/
def cost (p v l : ℝ) :=
  (a₁+b₁+q₁)*p + G₀*w*(√(p-v)+√(3*l))^2 + z₀*(1+2*ν-3*w)*l

variable {p v l : ℝ} {D : ℕ → ℝ}

/-- Charge the first length and use the bound for the rest. -/
lemma head {x z y : ℝ} (h : 0 ≤ D 2) (b : D 1 ≤ p-v)
    (c : x ≤ p+D 1-D 2) (s : z ≤ (√(D 1)+√(3*l))^2)
    (r : y ≤ bound p l D 2) :
    w*(a₁*x+G₀*z) + α*y + q₁*v ≤ cost p v l := by
  have a := mul_le_mul_of_nonneg_left r alpha_pos.le
  have d := mul_le_mul_of_nonneg_right head_le (mul_nonneg w_pos.le h)
  have f := congrArg (fun t => z₀*l*t) wait
  have g := congrArg (fun t => p*t) unroll
  have t := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (c.trans (sub_le_sub (add_le_add le_rfl b) le_rfl)) a_pos.le)
    (mul_le_mul_of_nonneg_left (s.trans
      (pow_le_pow_left₀ (by positivity) (add_le_add (sqrt_le_sqrt b) le_rfl) _)) g_pos.le))
    w_pos.le
  simp only [bound,Nat.cast_ofNat,w,ν,cost,q₁] at a d t ⊢
  dsimp only at f g
  linarith only [a,d,f,g,t]

/-- Isolate the initial term and absorb the shifted coefficient into the tail. -/
lemma initial (c s x y : ℝ) :
    a₁*(w*c+α*x)+b₁*x+G₀*(w*s+α*y) =
    w*(a₁*c+G₀*s)+α*(u*x+G₀*y) := by
  have g := congrArg (fun t => t*x) unroll
  dsimp only at g
  linarith only [g]

end Bill
end

/-! The two traces on the residual input
and the same traces after averaging the remaining length geometrically (sec:ramp). -/
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

section
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
open Fee

variable (j : ℕ)
local notation "C₁" => (Channel.variance (primary S))
local notation "C₂" => (Channel.variance (primary R))

variable (X : Op ι) (Y : Op κ)

/-- Average of two iterated observables paired with opposite residuals. -/
def track :=
  (pair v (repeatL S j X) n.W + pair v m.W (repeatL R j Y))/2

/-- Continue a fixed length by an independent geometric tail. -/
def future := track v m n j (geo S X) (geo R Y)

/-- Directional variance contribution at a specified length. -/
def lengthC := track v m n j C₁ C₂
/-- Directional variance after the geometric continuation. -/
def futureC := future v m n j C₁ C₂
/-- Successful mass after the geometric continuation. -/
def futureS := future v m n j m.good n.good
/-- Weighted cost of both future contributions. -/
def futureCost := Bill.u*futureC v m n j + Bill.G₀*futureS v m n j

/-- Unroll the geometric average after a fixed word. -/
lemma geo_word :
    repeatL S j (geo S X) =
    Bill.w • repeatL S j X + α • repeatL S (j+1) (geo S X) := by
  rw [prev]
  change repLin S j (geo S X) =
    Bill.w • repLin S j X + α • repLin S j (L S (geo S X))
  conv_lhs => rw [geo_eq,map_add,map_smul,map_smul]
  rfl

/-- Separate the first term of the future observable. -/
theorem future_step :
    future v m n j X Y =
    Bill.w*track v m n j X Y + α*future v m n (j+1) X Y := by
  unfold future track
  rw [geo_word,geo_word (S:=R)]
  simp only [pair_add_left,pair_add_right,pair_smul_l,pair_smul_r]
  ring

/-- Bound a continued observable by the initial residual mass. -/
theorem future_cap (h : X ≤ 1) (g : Y ≤ 1) :
    future v m n j X Y ≤ res₂ v m n := by
  rw [future,track,res₂,add_comm (pair v m.W 1)]
  exact div_le_div_of_nonneg_right (add_le_add
    (pair_le_l v ((rep_mono S j (geo_bound S h)).trans (rep_le ..)) n.W_pos)
    (pair_le_r v m.W_pos ((rep_mono R j (geo_bound R g)).trans (rep_le ..)))) (by norm_num)

end

/-! The increase of full trace loss
covers the next directional term for both residual densities (sec:ramp). -/
section
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

variable (j : ℕ)
local notation "Dⱼ" => (distance v (S₁) (S₂) j)
local notation "p₂" => (e.rawP M N v)
local notation "δ" => (slack v (e:=e) M N)
open Fee

section

omit [DecidableEq F] in
/-- Primary variance is at most the identity. -/
lemma variance_one (S : Scan F ι) : Channel.variance (primary S) ≤ 1 := by
  have a := L_pos S 1 zero_le_one
  rwa [L_one,sub_nonneg] at a

/-- Charge the next directional variance to the increase in lost mass. -/
theorem consume : lengthC v m n j ≤ p₂+δ j-δ (j+1) := by
  have a := pair_le_r v (rep_pos (S₁) j _ (Player.primary_pos (S₁))) n.W_le
  have b := pair_le_l v m.W_le (rep_pos (S₂) j _ (Player.primary_pos (S₂)))
  simp only [lengthC,track,slack,lost,volume,Nat.cast_add,Nat.cast_one,prev,L_one,
    rep_sub,pair_sub_l,pair_sub_r]
  linarith only [a,b]

/-- Bound the future cost uniformly in the starting length. -/
lemma future_limit :
    futureCost v m n j ≤ (Bill.u+Bill.G₀)*res₂ v m n := by
  rw [futureCost,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (future_cap v m n j _ _ (variance_one _) (variance_one _))
      Bill.u_pos.le)
    (mul_le_mul_of_nonneg_left (future_cap v m n j _ _ m.good_le n.good_le) Bill.g_pos.le)

/-- Split the future cost into current and discounted future terms. -/
lemma expand_future :
    futureCost v m n j = Bill.w*(Bill.u*lengthC v m n j + Bill.G₀*survived v m n j) +
      α*futureCost v m n (j+1) := by
  unfold futureCost futureC futureS
  rw [future_step v m n j V₁ V₂,future_step v m n j m.good n.good]
  unfold lengthC track survived
  ring

/-- The mean prediction error is nonnegative. -/
lemma err_nn : 0 ≤ err₂ v m n :=
  div_nonneg (add_nonneg (bad_pos ..) (bad_pos ..)) (by norm_num)

end

/-! Dinur/paper/costbatch.tex, summing the remaining terms.
This is the principal part with the negative q₁ vW term retained. -/

/-- Apply the tail estimate after the first length (sec:ramp). -/
theorem after_one : futureCost v m n 2 ≤ Bill.bound p₂ (err₂ v m n) δ 2 := by
  have hp := ((vW_nn v M N m n).trans (vW_le v M N m n)).trans (variance_cap v e M N)
  exact Bill.tail _ hp (err_nn v M N m n) (slack_nn v M N) (future_limit v M N m n)
    (expand_future v M N m n) (consume v M N m n)
    (fun k hk => transfer_price v M N m n k (by omega))

/-- Price the principal contribution keeping the first residual variance deduction (sec:ramp). -/
theorem principal_price :
    Bill.a₁*futureC v m n 1 + Bill.b₁*futureC v m n 2 + Bill.G₀*futureS v m n 1 +
      Bill.q₁*vW v M N m n ≤ Bill.cost p₂ (vW v M N m n) (err₂ v m n) := by
  have a : δ 1 ≤ p₂-vW v M N m n := by
    rw [slack,loss_one,Nat.cast_one,one_mul]
    exact sub_le_sub_left (vW_le v M N m n) _
  have r := transfer_price v M N m n 1 (by norm_num)
  norm_num only [Nat.cast_one, mul_one,show (1:ℝ)+2 = 3 by norm_num] at r
  have b := Bill.head (slack_nn v M N 2) a (consume v M N m n 1) r (after_one v M N m n)
  rw [futureCost] at b
  unfold futureC futureS
  rw [future_step v m n 1 V₁ V₂,future_step v m n 1 m.good n.good,Bill.initial]
  exact b

end

/-! Dinur/paper/costbatch.tex, fluctuation input. For the fixed
parameters R₁ equals q₁. Prove the bound directly in operator order (sec:ramp). -/
section
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
open Fee

variable (j : ℕ)
local notation "C₁" => (Channel.variance (primary S))
local notation "C₂" => (Channel.variance (primary R))
open Bill

/-- The remaining signed operator after the two batch deductions. -/
def remainderOp := a₁ • C₁ + b₁ • L S C₁ + G₀ • m.good

/-- The complement of primary variance is positive. -/
lemma variance_capacity : 0 ≤ 1-C₁ := by
  rw [← L_one]
  exact L_pos S 1 zero_le_one

/-- Bound the geometric remainder by the initial variance price. -/
theorem fluct_cap : geo S (remainderOp m) ≤ q₁ • (1:Op ι) := by
  have b : b₁ • L S C₁ ≤ 0 := by
    rw [← neg_nonneg,← neg_smul]
    exact smul_nonneg (neg_nonneg.mpr b_neg.le) (L_pos _ _ (Player.primary_pos _))
  have g : G₀ • m.good ≤ q₁ • (1-C₁) :=
    (smul_le_smul_of_nonneg_left m.good_cap g_pos.le).trans
      (smul_le_smul_of_nonneg_right g_le (variance_capacity (S:=S)))
  have a : remainderOp m ≤ a₁ • C₁ + q₁ • (1-C₁) :=
    add_le_add (add_le_of_nonpos_right b) g
  rw [← resol_step S (geo S _),← resol_step S (q₁ • (1:Op ι))]
  apply resol_mono
  rw [step_geo,map_smul,step_eq,L_one]
  refine (smul_le_smul_of_nonneg_left a w_pos.le).trans_eq ?_
  unfold q₁ w
  module

variable {X : Op ι}

/-- Mass lost in replacing line pinching by the mean channel equals the variance trace. -/
lemma fluct_mass :
    tr (D S X - L S X) = tr (C₁*X) := by
  have a := D_trace S 1 X
  have b := L_trace S 1 X
  rw [D_one,Matrix.one_mul,Matrix.one_mul] at a
  rw [L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub,Matrix.one_mul] at b
  rw [tr_sub]
  linarith only [a,b]

/-- Separate the mean channel input and pay for the remaining fluctuation. -/
theorem fluctuate (h : 0 ≤ X) :
    tr (remainderOp m*geo S (D S X)) ≤
    tr (L S (geo S (remainderOp m))*X) + q₁*tr (C₁*X) := by
  have g := bound_left (fluct_cap m) (sub_nonneg.mpr (compare_channels S _ h))
  rw [Matrix.smul_mul,Matrix.one_mul,tr_smul,fluct_mass,Matrix.mul_sub,tr_sub] at g
  rw [← geo_trace,L_trace]
  linarith only [g]

end

/-! Combine the principal and fluctuation
inputs, with both negative coefficients kept after the positive inverse (sec:ramp). -/
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

variable (j : ℕ)
local notation "Dⱼ" => (distance v (S₁) (S₂) j)
local notation "p₂" => (e.rawP M N v)
open Bill

omit [DecidableEq F] in
/-- Geometric averaging commutes with a single mean channel step. -/
lemma commute_geo (S : Scan F ι) (X : Op ι) :
    geo S (L S X) = L S (geo S X) := by
  apply step_inj S
  rw [step_geo,step_eq]
  have e := congrArg (L S) (step_geo S X)
  rwa [step_eq,L_sub,L_scale,L_scale,eq_comm] at e

/-- Express the principal term via the two geometric observables. -/
lemma expand_remainder :
    pair v (L (S₁) (geo (S₁) (remainderOp m))) n.W =
    a₁*pair v (repeatL (S₁) 1 (geo (S₁) V₁)) n.W +
    b₁*pair v (repeatL (S₁) 2 (geo (S₁) V₁)) n.W +
    G₀*pair v (repeatL (S₁) 1 (geo (S₁) m.good)) n.W := by
  simp only [remainderOp,map_add,map_smul,L_add,L_scale,commute_geo,pair_add_left,
    pair_smul_l]
  rfl

/-- Price the fluctuation of one residual input by its directional variance. -/
theorem one_remainder :
    post v M N n (remainderOp m) ≤
      a₁*pair v (repeatL (S₁) 1 (geo (S₁) V₁)) n.W +
      b₁*pair v (repeatL (S₁) 2 (geo (S₁) V₁)) n.W +
      G₀*pair v (repeatL (S₁) 1 (geo (S₁) m.good)) n.W + q₁*pair v V₁ n.W := by
  have a := fluctuate m (residual_pos v n)
  rw [residual,weighted_trace,weighted_trace,expand_remainder] at a
  exact a

/-- Combine both orientations of the principal and fluctuation estimates. -/
theorem remainder_price :
    (post v M N n (remainderOp m) + post (reverse v) N M m (remainderOp n))/2 ≤
    Bill.cost p₂ (vW v M N m n) (err₂ v m n) := by
  have a := one_remainder v M N m n
  have b := one_remainder (reverse v) N M n m
  simp only [flip_pair] at b
  have c := principal_price v M N m n
  unfold futureC futureS future track vW at c
  unfold vW
  linarith only [a,b,c]

end Grove
end MIPStar.GapFormal.ScalePrice
