import Connes.GapFormal.CollisionResult
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype

/-! costrank.tex eq:rank. Decreasing rearrangement on a finite alphabet. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

section

/-- Rank indices of a finite alphabet. -/
abbrev Rank (A : Type) [Fintype A] := Fin (Fintype.card A)

variable (u v : A → ℝ)

/-- Permutation listing the alphabet in decreasing order of weight. -/
def order : Rank A ≃ A :=
  (Tuple.sort (fun i => -u ((Fintype.equivFin A).symm i))).trans (Fintype.equivFin A).symm

/-- Weights rearranged in decreasing order. -/
def down (i : Rank A) := u (order u i)

/-- The rearranged vector is antitone. -/
lemma desc : Antitone (down u) := by
  intro i j h
  exact neg_le_neg_iff.mp
    (Tuple.monotone_sort (fun l => -u ((Fintype.equivFin A).symm l)) h)

/-- Sorting preserves total mass. -/
lemma down_sum : ∑ i, down u i = ∑ i, u i := (order u).sum_comp u

/-- Sorting preserves the sum of squared weights. -/
lemma down_mass : mass (down u) = mass u := (order u).sum_comp (fun i => (u i)^2)

/-- A decreasing vector pairs best with the decreasing rearrangement. -/
lemma down_pair {z : Rank A → ℝ} (h : Antitone z) (e : Rank A ≃ A) :
    (∑ i, z i * u (e i)) ≤ inner z (down u) := by
  have g := (h.monovary (desc u)).sum_mul_comp_perm_le_sum_mul
    (σ:=e.trans (order u).symm)
  simpa only [inner,down,Equiv.trans_apply,Equiv.apply_symm_apply] using g

/-- Sorting both vectors bounds the pairing under any matching. -/
lemma down_rearrange (e : Equiv.Perm A) :
    (∑ i, u i * v (e i)) ≤ inner (down u) (down v) := by
  rw [← (order u).sum_comp (fun i => u i * v (e i))]
  exact down_pair v (desc u) ((order u).trans e)

/-- Decreasing rearrangement can only increase the original pairing. -/
theorem down_inner : inner u v ≤ inner (down u) (down v) :=
  down_rearrange u v (Equiv.refl _)

/-- Expand squared distance into the two squared masses and the inner product. -/
lemma dist_eq : dist u v = mass u + mass v - 2*inner u v := by
  simp only [dist,mass,inner,sub_sq,sum_add_distrib,sum_sub_distrib,
    mul_assoc,← Finset.mul_sum]
  ring

/-- Sorting both vectors contracts their Euclidean distance. -/
theorem down_contract : dist (down u) (down v) ≤ dist u v := by
  rw [dist_eq,down_mass,down_mass,dist_eq]
  linarith only [down_inner u v]

end

/-! costrank.tex. The first two ranks and their elementary inequalities (sec:directions). -/
section
variable [Nontrivial A]

/-- First position in a nonempty ranked alphabet. -/
def one (A : Type) [Fintype A] [Nontrivial A] : Rank A :=
  ⟨0,Fintype.card_pos⟩
/-- Second position when the alphabet has at least two entries. -/
def two (A : Type) [Fintype A] [Nontrivial A] : Rank A :=
  ⟨1,Fintype.one_lt_card_iff_nontrivial.mpr inferInstance⟩

/-- The first position precedes the second. -/
lemma before (A : Type) [Fintype A] [Nontrivial A] : one A < two A :=
  show (0:ℕ) < 1 by decide

/-- The first rank precedes or equals any rank. -/
lemma first_le (i : Rank A) : one A ≤ i := Nat.zero_le _

/-- The second rank precedes or equals every rank except the first. -/
lemma second_le {i : Rank A} (h : i ≠ one A) : two A ≤ i := by
  have k : i.val ≠ 0 := fun w => h (Fin.ext w)
  exact Nat.one_le_iff_ne_zero.mpr k

variable (u : A → ℝ)

/-- A selected entry of maximum weight. -/
def champion := order u (one A)
/-- A selected maximum among the remaining entries. -/
def runner := order u (two A)

/-- The two selected entries are distinct. -/
lemma ranked : champion u ≠ runner u :=
  fun k => (before A).ne ((order u).injective k)

/-- The leading weight dominates every entry. -/
lemma peak (i : A) : u i ≤ down u (one A) := by
  obtain ⟨j,rfl⟩ := (order u).surjective i
  exact desc u (first_le j)

/-- The second weight dominates every entry other than the selected maximum. -/
lemma next_peak {i : A} (h : i ≠ champion u) : u i ≤ down u (two A) := by
  obtain ⟨j,rfl⟩ := (order u).surjective i
  exact desc u (second_le (fun w => h (congrArg (order u) w)))

/-- Two distinct entries above a threshold force the second weight above it. -/
lemma two_peak {r : ℝ} {i j : A} (h : i ≠ j) (a : r ≤ u i) (b : r ≤ u j) :
    r ≤ down u (two A) := by
  by_cases v : i = champion u
  · exact b.trans (next_peak u (fun w => h (v.trans w.symm)))
  exact a.trans (next_peak u v)

omit [Nontrivial A] in
/-- Two distinct nonnegative entries sum to at most the full sum. -/
lemma pair_le (f : A → ℝ) (p : ∀ i, 0 ≤ f i) {i j : A} (h : i ≠ j) :
    f i + f j ≤ ∑ a, f a := by
  have e := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset A))
    (f:=f) (fun x _ _ => p x)
  simpa only [sum_pair h] using e

end

/-! costrank.tex eq:signed. A supporting line for the lower branch. -/
section
variable {b a c G d t w s l x y z e r u v : ℝ}

section

/-- Sufficient coefficients for one rank comparison. -/
structure Support (G d a c t : ℝ) : Prop where
  gp : 0 ≤ G
  dp : 0 < d
  ap : a < 1
  tp : 0 ≤ t
  tu : t ≤ G
  cost : t - G*a ≤ c*(1-a)
  tang : G-t ≤ d*(1-a)^2
  high : ∀ x, G*x-t ≤ d*(x-a)^2

namespace Support
variable (h : Support G d a c t)
include h

/-- Slope parameter in the lower branch supporting line. -/
def tilt (G t a : ℝ) := (G-t)/(1-a)^2

/-- Control the supporting slope by the quadratic price. -/
lemma tilt_range : 0 ≤ tilt G t a ∧ tilt G t a ≤ d := by
  have p : 0 < (1-a)^2 := sq_pos_of_pos (sub_pos.mpr h.ap)
  exact ⟨div_nonneg (sub_nonneg.mpr h.tu) p.le,(div_le_iff₀ p).mpr h.tang⟩

/-- Minorize the lower branch after multiplying by its denominator. -/
lemma minor (p : b ≤ 1) :
    t-G*b ≤ (1-b)*(c+tilt G t a*(a-b)) := by
  have g : tilt G t a * (1-a)^2 = G-t :=
    div_mul_cancel₀ _ (sq_pos_of_pos (sub_pos.mpr h.ap)).ne'
  have v := mul_nonneg h.tilt_range.1 (sq_nonneg (a-b))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.ap)
  linarith only [mul_nonneg (sub_nonneg.mpr h.ap.le) v,congrArg (fun r : ℝ => r*(a-b)) g,
    mul_le_mul_of_nonneg_left h.cost (sub_nonneg.mpr p)]

/-- Pay for the supporting line error by two quadratic terms. -/
lemma finish (p : 0 ≤ l) :
    (c+tilt G t a*(a-b))*l ≤ d*(b-a)^2+c*l+d*l^2/4 := by
  have m := mul_nonneg h.dp.le (sq_nonneg (b-a+l/2))
  have z := mul_nonneg h.dp.le (sq_nonneg (b-a))
  have y := mul_nonneg h.dp.le (sq_nonneg l)
  rcases le_total b a with g|g
  · linarith only [m,mul_le_mul_of_nonneg_right h.tilt_range.2
      (mul_nonneg (sub_nonneg.mpr g) p)]
  · linarith only [z,y,mul_nonneg (mul_nonneg h.tilt_range.1 (sub_nonneg.mpr g)) p]

end Support

end

/-! Combine the two upper bounds for the modal probability. -/

/-- Combine the two modal bounds with the supporting line. -/
lemma Support.line (h : Support G d a c t) (p : 0 ≤ l) (q : 0 ≤ e)
    (cp : 0 ≤ c) (f : s ≤ 1) (k : w ≤ b*s+e) (g : w ≤ s+l) :
    G*w ≤ t*s + d*(b-a)^2 + c*l + d*l^2/4 + G*e := by
  rcases le_or_gt t (G*b) with m|m
  · have r := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr m)
    linarith only [h.high b,r,mul_nonneg cp p,mul_nonneg h.dp.le (sq_nonneg l),
      mul_le_mul_of_nonneg_left k h.gp]
  have u : b < 1 := by
    by_contra! a
    linarith only [m,h.tu,mul_le_mul_of_nonneg_left a h.gp]
  have v := mul_le_mul_of_nonneg_right (h.minor u.le) p
  have i := mul_le_mul_of_nonneg_left (h.finish (b:=b) p) (sub_nonneg.mpr u.le)
  have j := mul_le_mul_of_nonneg_left (show w - e ≤ s+l by linarith only [q,g])
    (sub_nonneg.mpr m.le)
  have y := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h.tu)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr u)
  linarith only [v,i,j,y]

/-- Numerical parameters for n=18, degree 14. -/
def gamma : ℝ := 433/100
/-- Excess price assigned to directional change. -/
def diff : ℝ := 333/100
/-- Boundary separating the direct and supporting line estimates. -/
def limit : ℝ := 656/1000
/-- Linear choice of the supporting point. -/
def pivot (x : ℝ) := 395/1000*x
/-- Coefficient of the linear error term. -/
def priceC (x : ℝ) := 1+x-diff*(1-x)/4
/-- Coefficient multiplying the modal bound. -/
def priceT (x : ℝ) := (gamma*x)*pivot x+(gamma*x)^2/(4*diff)

/-! costrank.tex, eq:signed. One linear choice over the lower interval. -/

/-- The linear error price is nonnegative on the lower interval. -/
lemma cost_pos (p : 0 ≤ x) : 0 ≤ priceC x := by
  unfold priceC diff
  linarith only [p]

/-- Compute the modal price with the actual quadratic coefficient. -/
lemma priceT_eq (x : ℝ) : priceT x = gamma*x*pivot x + (gamma*x)^2*25/333 := by
  unfold priceT diff
  ring

/-- Verify the support conditions throughout the lower interval. -/
lemma supported (p : 0 ≤ x) (q : x ≤ 914/1000) :
    Support (gamma*x) diff (pivot x) (priceC x) (priceT x) := by
  have u := mul_nonneg p (sub_nonneg.mpr q)
  constructor <;> simp only [priceC,priceT_eq,pivot,gamma,diff]
  · linarith only [p]
  · norm_num
  · linarith only [q]
  · linarith only [sq_nonneg x]
  · linarith only [p,u]
  · linarith only [q,u]
  · linarith only [sq_nonneg (1-395/1000*x-433*x/666)]
  · intro y
    linarith only [sq_nonneg (y-395/1000*x-433*x/666)]

/-! costrank.tex, eq:direct and eq:signed with H=.656. -/

/-- The signed main term, with raw second moments of b and l in the last two slots. -/
def main (b l w r t : ℝ) := gamma*b*w - diff*r - (1+b)*l - diff*(t-l^2)

/-- The direct branch gives the required strict upper bound. -/
lemma direct (p : 914/1000 ≤ b) (m : l ≤ 1-b)
    (k : w ≤ limit+l) (i : b^2 ≤ r) (j : l^2 ≤ t) :
    main b l w r t < 9/1000 := by
  have bp : 0 ≤ gamma*b := by unfold gamma; linarith only [p]
  have u : 0 ≤ diff*b-1 := by unfold diff; linarith only [p]
  have x := mul_le_mul_of_nonneg_left k bp
  have y := mul_le_mul_of_nonneg_left m u
  unfold main gamma diff
  unfold gamma limit at x
  unfold diff at y
  linarith only [x,y,i,j,p,sq_nonneg (b-914/1000)]

/-- The signed supporting line gives the required strict upper bound. -/
lemma signed (m : l ≤ 1-b) (n : 0 ≤ l) (j : l^2 ≤ t)
    (k : gamma*b*w ≤ priceT b*limit + diff*(r-2*pivot b*b+(pivot b)^2) +
      priceC b*l + diff*t/4 + gamma*b*(103/10000)) :
    main b l w r t < 9/1000 := by
  simp only [main,priceC,priceT_eq,pivot,limit,gamma,diff] at k ⊢
  linarith only [k,mul_le_mul_of_nonneg_right m n,j,
    sq_nonneg (b-446/1300),sq_nonneg b]

end

/-! Integrate the signed bound across lines. -/
section
variable (p : Draw A) (b l w s e : A → ℝ)

/-- Evaluate the expression on the means and second moments of the line variables
(sec:directions). -/
def signedMean := main (p.E b) (p.E l) (p.E w) (p.E fun i => (b i)^2)
  (p.E fun i => (l i)^2)

/-- Average the two pointwise bounds and preserve the strict margin (sec:directions). -/
theorem average_signed (bp : ∀ i, 0 ≤ b i) (lp : ∀ i, 0 ≤ l i) (ep : ∀ i, 0 ≤ e i)
    (lp' : ∀ i, l i ≤ 1-b i) (sp : ∀ i, s i ≤ 1)
    (k : ∀ i, w i ≤ b i*s i+e i) (g : ∀ i, w i ≤ s i+l i)
    (he : p.E e ≤ 103/10000) (hs : p.E s ≤ limit) : signedMean p b l w < 9/1000 := by
  have bp' := p.nn bp
  have lm := p.mono lp'
  rw [p.sub,p.const] at lm
  have j := sub_nonneg.mp (variance_pos p l)
  unfold signedMean
  rcases le_total (p.E b) (914/1000) with r|r
  · have a := supported bp' r
    have i := p.mono (fun x => a.line (lp x) (ep x) (cost_pos bp') (sp x) (k x) (g x))
    simp only [show ∀ x : ℝ, diff*x^2/4 = diff/4*x^2 by intro x; ring,
      sub_sq,p.add,p.sub,p.scale,p.scale',p.const] at i
    apply signed lm (p.nn lp) j
    linarith only [i,mul_le_mul_of_nonneg_left hs a.tp,mul_le_mul_of_nonneg_left he a.gp]
  · have f := p.mono g
    rw [p.add] at f
    exact direct r lm (f.trans (add_le_add_left hs _)) (sub_nonneg.mp (variance_pos p b)) j

end

/-! costrank.tex, covariance and root margins for d=14 and g=4.33 (sec:directions). -/
section
variable {b a c G d t w s l x y z e r u v : ℝ}

/-- Rational upper bound on the incidence correlation. -/
def radius : ℝ := 8053/1000000
/-- Chosen slack in the covariance estimate. -/
def slack : ℝ := 12/1000

/-- The squared correlation fits inside the squared radius. -/
lemma rad_ok : 0 < radius ∧ W.s₀ ≤ radius^2 := by norm_num [radius,W.s₀]
/-- The chosen covariance slack is positive. -/
lemma slack_ok : 0 < slack := by norm_num [slack]

/-- Check the weighted covariance allowance. -/
lemma cov_price (hr : r-2*c ≤ v) (hw : w+gamma*v ≤ θ) (pw : 0 ≤ w)
    (hδ : (1-Grove.h)*e ≤ Grove.h*w)
    (bound : 2*c ≤ (radius+slack)*r + slack⁻¹*e) :
    2*gamma*c ≤ 1003/100000 := by
  rw [show slack⁻¹ = 250/3 by norm_num [slack]] at bound
  simp only [θ,gamma,radius,slack,Grove.h] at hw hδ bound ⊢
  linarith only [hw,hδ,bound,hr,pw]

/-- Control the averaged square root error at degree fourteen. -/
lemma root_price (p : Draw A) (f : A → ℝ) (pos : ∀ i, 0 ≤ f i)
    (hw : w ≤ θ) (hδ : (1-Grove.h)*p.E f ≤ Grove.h*w) :
    p.E (fun i => Grove.h + 2*√(f i)) ≤ 103/10000 := by
  have u := p.nn fun i => sq_nonneg (√(f i)-512/100000)
  simp only [sub_sq,Real.sq_sqrt (pos _),p.sub,p.add,p.scale',p.scale,p.const] at u
  rw [p.add,p.const,p.scale]
  simp only [θ,Grove.h] at hw hδ ⊢
  linarith only [u,hw,hδ]

/-! costrank.tex, eq:rank. Algebra of the rank and moment estimates. -/

/-- Translate the moment and rank hypotheses into the scalar comparison. -/
lemma rank_main (hw : 1-x+gamma*(x-y) ≤ θ) (hy : y ≤ u+c)
    (hu : u ≤ z-b*(b-w)/2) (hz : 2*z ≤ 1+b^2-(1+b)*l)
    (hx : 2*x ≥ 2*z+(r-b^2)+(t-l^2)) :
    1-2*θ ≤ main b l w r t+2*gamma*c := by
  unfold main diff gamma
  unfold gamma at hw
  linarith only [hw,hy,hu,hz,hx]

/-- The strict rank and covariance margins contradict the assumed loss threshold. -/
lemma incompatible (p : 1-2*θ ≤ x+2*gamma*c) (q : 2*gamma*c ≤ 1003/100000)
    (k : x < 9/1000) : False := by
  unfold θ at p
  linarith only [p,q,k]

end

/-! costrank.tex, matching the largest entry in each nonempty class (sec:directions). -/
section

omit [Fintype B] in
/-- Extend a matching of two injective families to a permutation. -/
lemma partial_perm (j k : B → A) (p : Function.Injective j) (q : Function.Injective k) :
    ∃ e : Equiv.Perm A, ∀ i, e (j i) = k i := by
  let f := (Equiv.ofInjective j p).symm.trans (Equiv.ofInjective k q)
  refine ⟨f.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem f (j i) (show j i ∈ Set.range j from ⟨i,rfl⟩)]
  simp only [f,Equiv.trans_apply,Equiv.ofInjective_symm_apply]
  rfl

variable (p : Draw B) (φ : B → A)

omit [Fintype A] in
/-- Choose a maximum weight element in a nonempty fiber. -/
lemma fibre_best (i : Set.range φ) :
    ∃ b, φ b = i.val ∧ ∀ j, φ j = i.val → p.w j ≤ p.w b := by
  obtain ⟨j,hj⟩ := i.prop
  have hn : (univ.filter fun b => φ b = i.val).Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image _ p.w hn
  exact ⟨b,(mem_filter.mp hb).2,fun k hk => hm k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩

/-- Pad the vector by zeros on the left summand. -/
def right (u : B → ℝ) : A ⊕ B → ℝ := Sum.elim (fun _ => 0) u

/-- Simultaneously match the maximal element of every nonempty fiber. -/
theorem match_max : ∃ e : Equiv.Perm (A ⊕ B),
    ∀ j, p.w j ≤ right p.w (e (Sum.inl (φ j))) := by
  choose f h m using fibre_best p φ
  let l : Set.range φ → A ⊕ B := fun i => Sum.inl i.val
  let r : Set.range φ → A ⊕ B := fun i => Sum.inr (f i)
  have kl : Function.Injective l := fun _ _ e => Subtype.ext (Sum.inl.inj e)
  have kr : Function.Injective r := by
    intro i j e
    exact Subtype.ext ((h i).symm.trans ((congrArg φ (Sum.inr.inj e)).trans (h j)))
  obtain ⟨e,he⟩ := partial_perm l r kl kr
  refine ⟨e,fun j => ?_⟩
  let a : Set.range φ := ⟨φ j,j,rfl⟩
  change p.w j ≤ right p.w (e (l a))
  rw [he]
  exact m a j rfl

end

/-! Padding and matching inequality for an arbitrary map (sec:directions). -/

/-- Pad the vector by zeros on the right summand. -/
def left (B : Type) (u : A → ℝ) : A ⊕ B → ℝ := Sum.elim u (fun _ => 0)

variable (u v : A → ℝ)

/-- Padding preserves total weight. -/
lemma left_sum : ∑ i, left B u i = ∑ i, u i := by
  simp [Fintype.sum_sum_type,left]

/-- Padding preserves squared mass. -/
lemma left_mass : mass (left B u) = mass u := by
  simp [mass,Fintype.sum_sum_type,left]

/-- Padding both vectors preserves the inner product. -/
lemma left_inner : inner (left B u) (left B v) = inner u v := by
  simp [inner,Fintype.sum_sum_type,left]

/-- Padding preserves squared distance. -/
lemma left_dist : dist (left B u) (left B v) = dist u v := by
  simp [dist,Fintype.sum_sum_type,left]

/-- Left padding also preserves squared mass. -/
lemma right_mass : mass (right (A:=B) u) = mass u := by
  simp [mass,Fintype.sum_sum_type,right]

variable (p : Draw B) (φ : B → A)

/-- Compare the original mass to the sorted pairing with its deterministic image. -/
theorem sorted_map :
    mass p.w ≤ inner (down (left B (p.map φ).w)) (down (right (A:=A) p.w)) := by
  obtain ⟨e,he⟩ := match_max p φ
  refine le_trans ?_ (down_rearrange _ _ e)
  rw [Fintype.sum_sum_type]
  simp only [left,Sum.elim_inr,Sum.elim_inl,zero_mul,sum_const_zero,add_zero]
  change mass p.w ≤ (p.map φ).E (fun i => right p.w (e (Sum.inl i)))
  rw [p.map_E]
  exact sum_le_sum fun j _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_left (he j) (p.pos j)

end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
