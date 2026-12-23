import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.GrovePlayer
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! A projector match test with exceptional fraction 13/q. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Maximum nontrivial match rate for a degree thirteen line test (eq:cutoff). -/
def h := (13/262144:ℝ)

/-- The match cutoff is positive (eq:cutoff). -/
lemma h_pos : 0 < h := by norm_num [h]

/-- Probability that a Boolean test accepts (eq:cutoff). -/
def rate (p : Draw A) (t : A → Bool) := p.E fun a => if t a then 1 else 0

/-- Per full answer, the report is either identical or matches on a fraction at most h of the
parameters (eq:cutoff). -/
structure Gate (A B ι : Type) [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] where
  p : Draw A
  Q : Projectors B ι
  hit : A → B → Bool
  few : ∀ b, rate p (fun a => hit a b) ≤ h ∨ rate p (fun a => hit a b) = 1

namespace Gate
variable [DecidableEq ι] (d : Gate A B ι)

/-- Probability of matching a fixed line answer (eq:cutoff). -/
def prob (b : B) := rate d.p (fun a => d.hit a b)

/-- Projector onto line answers matching at a given parameter (eq:cutoff). -/
def test (a : A) := BridgeWalsh.select d.Q (d.hit a)

/-- Mean match operator on a line (eq:cutoff). -/
def M := mix d.p.w d.test

/-- Mean mismatch operator on a line (eq:cutoff). -/
def J := 1-d.M

/-- Mismatch cost on a vector (eq:cutoff). -/
def bad (u : ι → ℂ) := RI u (d.J *ᵥ u)

/-- Each parameter test is an orthogonal projector (eq:cutoff). -/
lemma orth (a : A) : Orth (d.test a) :=
  ⟨select_star d.Q (d.hit a),select_proj d.Q (d.hit a)⟩

/-- The mean match is positive (eq:cutoff). -/
lemma M_pos : 0 ≤ d.M := mix_nn d.p.pos _ fun a => proj_pos (d.orth a)

/-- The mean match is at most the identity (eq:cutoff). -/
lemma M_le : d.M ≤ 1 := mix_le d.p.pos d.p.total _ fun a => proj_le (d.orth a)

/-- The mean mismatch is positive (eq:cutoff). -/
lemma J_pos : 0 ≤ d.J := sub_nonneg.mpr d.M_le

/-- The mean mismatch is at most the identity (eq:cutoff). -/
lemma J_le : d.J ≤ 1 := sub_le_self _ d.M_pos

/-- Mismatch cost is nonnegative (eq:cutoff). -/
lemma bad_nn (u : ι → ℂ) : 0 ≤ d.bad u := ScalePrice.Grove.ip_pos d.J_pos _

/-- Mismatch cost is at most the squared norm (eq:cutoff). -/
lemma bad_le (u : ι → ℂ) : d.bad u ≤ N₂ u :=
  (to_forms d.J_le u).trans_eq (by rw [one_mulVec,ip_self])

/-- The mean match acts on each answer projector by its match probability (eq:cutoff). -/
lemma apply_Q (b : B) : d.M*d.Q.E b = d.prob b • d.Q.E b := by
  rw [M,← m_right,prob,rate,← m_point]
  refine m_cong _ fun a => ?_
  rw [test,select_apply]
  split <;> simp

/-- The same action holds with the answer projector on the left (eq:cutoff). -/
lemma Q_M (b : B) : d.Q.E b*d.M = d.prob b • d.Q.E b := by
  have e := congrArg Matrix.conjTranspose (d.apply_Q b)
  simpa only [conjTranspose_mul,(d.Q.pos b).posSemidef.isHermitian.eq,
    d.M_pos.posSemidef.isHermitian.eq,conjTranspose_smul,star_trivial] using e

/-- Every match probability is nonnegative (eq:cutoff). -/
lemma prob_nn (b : B) : 0 ≤ d.prob b := by
  unfold prob rate
  exact d.p.nn fun a => by split <;> simp

/-- Every match probability is at most one (eq:cutoff). -/
lemma prob_le (b : B) : d.prob b ≤ 1 := by
  rw [prob,rate]
  exact (d.p.mono (g:=fun _ => (1:ℝ)) fun a => by split <;> simp).trans_eq (d.p.const _)

/-- Expand mismatch cost in the line answer subspaces (eq:cutoff). -/
lemma bad_eq (u : ι → ℂ) :
    d.bad u = ∑ b, (1-d.prob b)*N₂ (d.Q.E b *ᵥ u) := by
  have e : d.J = ∑ b, (1-d.prob b) • d.Q.E b := by
    conv_lhs => rw [← Matrix.mul_one d.J,← d.Q.sum,Matrix.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [J,Matrix.sub_mul,Matrix.one_mul,apply_Q,sub_smul,one_smul]
  simp only [bad,e,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r,energy u (HS.orth _ _)]
end Gate
end

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Gate
variable [DecidableEq ι] (d : Gate A B ι) (u v : ι → ℂ)

/-- Resolve the mean vector into the individual answer spaces (sec:label). -/
lemma on_mean (b : B) :
    d.Q.E b *ᵥ (d.M *ᵥ u) = d.prob b • (d.Q.E b *ᵥ u) := by
  rw [mulVec_mulVec,Q_M,smul_mulVec]

/-- Applying the mean match reduces mismatch by the squared cutoff (sec:label). -/
lemma missed_mean : d.bad (d.M *ᵥ u) ≤ h^2*d.bad u := by
  simp only [bad_eq,on_mean,sq_scale,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rcases (show d.prob b ≤ h ∨ d.prob b = 1 from d.few b) with e|e
  · rw [← mul_assoc,← mul_assoc,mul_comm (h^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d.prob_nn b) e 2)
        (sub_nonneg.mpr (d.prob_le b))) (sq_nonnegative _)
  · simp [e]

/-- Expand the acceptance form by answer probabilities (sec:label). -/
lemma accepted :
    RI u (d.M *ᵥ u) = ∑ b, d.prob b*N₂ (d.Q.E b *ᵥ u) := by
  have e := d.bad_eq u
  rw [bad,J,sub_mulVec,one_mulVec,ip_sub_r,ip_self] at e
  simp only [sub_mul,one_mul,sum_sub_distrib,Leakage.resolve] at e
  linarith only [e]

/-- Vector obtained by testing one sampled parameter (sec:label). -/
def sampled (a : A) := d.test a *ᵥ u

/-- The mean of the tested vectors is the mean operator applied to the input (sec:label). -/
lemma expected : d.p.mean (d.sampled u) = d.M *ᵥ u := (apply_mix ..).symm

/-- The within-line variance costs at most the cutoff times mismatch (sec:label). -/
lemma sampled_var : Moving.var d.p (d.sampled u) ≤ h*d.bad u := by
  have e : d.p.E (fun a => N₂ (d.sampled u a)) = RI u (d.M *ᵥ u) := by
    simp only [M,m_ip,sampled,energy u (d.orth _)]
  rw [Moving.var,e,expected,accepted,← Leakage.resolve d.Q (d.M *ᵥ u),bad_eq]
  simp only [on_mean,sq_scale,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← sub_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonnegative _)
  rcases (show d.prob b ≤ h ∨ d.prob b = 1 from d.few b) with k|k
  · nlinarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (d.prob_le b))]
  · simp [k]
end Gate
end

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Bound the squared norm of a mean by support probability times mean energy (eq:cutoff). -/
lemma sparse_mean (p : Draw A) (t : A → Bool) (u : A → ι → ℂ)
    (e : ∀ a, t a = false → u a = 0) :
    N₂ (p.mean u) ≤ rate p t * p.E (fun a => N₂ (u a)) := by
  let f : A → ℝ := fun a => if t a then 1 else 0
  let m := p.mean u
  have g (a) : 0 ≤ f a := by unfold f; split <;> simp
  have k (a) : RI m (u a) ≤ √(f a*N₂ m)*√(N₂ (u a)) := by
    rw [← sqrt_mul (mul_nonneg (g _) (sq_nonnegative _))]
    apply le_sqrt_of_sq_le
    cases ht : t a
    · simp [e a ht,BridgeWalsh.ip,BridgeJoin.sq]
    · simpa only [f,ht,if_true,one_mul] using cauchy m (u a)
  have b := p.cs (fun a => mul_nonneg (g a) (sq_nonnegative m))
    (fun _ => sq_nonnegative _) k
  rw [← Draw.mean_ip,Draw.scale',← sqrt_mul (mul_nonneg (p.nn g) (sq_nonnegative _))] at b
  change N₂ m ≤ √(p.E f*N₂ m*p.E (fun a => N₂ (u a))) at b
  rcases (sq_nonnegative m).eq_or_lt with r|r
  · change N₂ m ≤ _
    rw [← r]
    exact mul_nonneg (p.nn g) (p.nn fun _ => sq_nonnegative _)
  apply le_of_mul_le_mul_left _ r
  have b' := (le_sqrt r.le (mul_nonneg
    (mul_nonneg (p.nn g) r.le) (p.nn fun a => sq_nonnegative (u a)))).mp b
  rw [pow_two,mul_comm (p.E f),mul_assoc] at b'
  exact b'

namespace Gate
variable [DecidableEq ι] (d : Gate A B ι) (u : A → ι → ℂ)

/-- An unmatched answer component vanishes on a supported array (eq:cutoff). -/
lemma off (e : ∀ a, d.test a *ᵥ u a = u a) (b : B) (a : A) (k : d.hit a b = false) :
    d.Q.E b *ᵥ u a = 0 := by
  have g := congrArg Matrix.conjTranspose (select_apply d.Q (d.hit a) b)
  rw [if_neg (by simp [k]),conjTranspose_zero,conjTranspose_mul,
    (d.Q.pos b).posSemidef.isHermitian.eq,select_star] at g
  rw [← e a,mulVec_mulVec,test,g,zero_mulVec]

/-- The mismatch of a supported mean costs at most the cutoff times its energy (eq:cutoff). -/
theorem supported (e : ∀ a, d.test a *ᵥ u a = u a) :
    d.bad (d.p.mean u) ≤ h*d.p.E (fun a => N₂ (u a)) := by
  have y : d.p.E (fun a => N₂ (u a)) =
      ∑ b, d.p.E (fun a => N₂ (d.Q.E b *ᵥ u a)) := by
    rw [← Draw.sum]
    simp only [Leakage.resolve]
  rw [bad_eq,y,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  have r : d.Q.E b *ᵥ d.p.mean u = d.p.mean (fun a => d.Q.E b *ᵥ u a) := by
    simp only [Draw.mean,Matrix.mulVec_smul,mulVec_sum]
  rw [r]
  have k := sparse_mean d.p (fun a => d.hit a b) _ (d.off u e b)
  have z : (1-d.prob b)*d.prob b ≤ h := by
    rcases (show d.prob b ≤ h ∨ d.prob b = 1 from d.few b) with p|p
    · nlinarith [sq_nonneg (d.prob b)]
    · rw [p]; simpa using h_pos.le
  refine (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (d.prob_le b))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right z (d.p.nn fun _ => sq_nonnegative _)
end Gate
end

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Gate
variable [DecidableEq ι] (d : Gate A B ι) (u v : ι → ℂ)

/-- The square root of mismatch satisfies the triangle inequality (sec:label). -/
lemma bad_add :
    √(d.bad (u+v)) ≤ √(d.bad u) + √(d.bad v) := by
  have g (w : ι → ℂ) : d.bad w = N₂ (root d.J_pos *ᵥ w) := by
    rw [sq_gram,Bridge.gram,root_star,root_sq]; rfl
  rw [g,g,g,mulVec_add]
  exact sqrt_le_iff.mpr ⟨by positivity,Stack.vector_add _ _⟩

/-- Moving the input changes root mismatch by at most its distance (sec:label). -/
lemma bad_move :
    √(d.bad u) ≤ √(d.bad v) + √(N₂ (u-v)) := by
  have k := d.bad_add v (u-v)
  rw [add_sub_cancel] at k
  exact k.trans (add_le_add le_rfl (sqrt_le_sqrt (d.bad_le _)))

/-- Bound mismatch after averaging a decomposition into matched and error terms (sec:label). -/
lemma cutoff (U V : A → ι → ℂ) (e : ∀ a, d.test a *ᵥ V a = V a) :
    √(d.bad (d.p.mean (fun a => U a + V a + d.sampled u a))) ≤
      √(d.p.E fun a => N₂ (U a)) + √h*√(d.p.E fun a => N₂ (V a)) +
      h*√(d.bad u) := by
  have m (x y : A → ι → ℂ) :
      d.p.mean (fun a => x a+y a) = d.p.mean x+d.p.mean y := by
    simp only [Draw.mean,smul_add,sum_add_distrib]
  rw [m,m,expected]
  refine (d.bad_add _ _).trans (add_le_add ((d.bad_add _ _).trans
    (add_le_add (sqrt_le_sqrt ((d.bad_le _).trans (d.p.jensen U))) ?_)) ?_)
  · rw [← sqrt_mul h_pos.le]; exact sqrt_le_sqrt (d.supported V e)
  · simpa only [sqrt_mul (sq_nonneg _),sqrt_sq h_pos.le] using sqrt_le_sqrt (d.missed_mean u)

end Gate
end
end MIPStar.GapFormal.HalfGap.Grove
end

/-! The exclusive estimate on incident lines and the legal code. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open HalfGap.Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- A parameter test for every line with the uniform parameter law (sec:label). -/
structure Cloud (F B ι : Type) [Fintype F] [Field F] [Fintype B] [Fintype ι] [DecidableEq ι] where
  gate : Line F → Gate F B ι
  uniform : ∀ w, (gate w).p = (Draw.uniform F)

namespace Cloud
variable [DecidableEq ι] (d : Cloud F B ι) (u v : ι → ℂ)

/-- Array of tested vectors indexed by line and parameter (sec:label). -/
def response (w : Line F) := (d.gate w).sampled u

/-- Mean mismatch cost over uniform lines (sec:label). -/
def cost := (Lns).E fun w => (d.gate w).bad u

/-- The mean mismatch cost is nonnegative (sec:label). -/
lemma nonneg : 0 ≤ d.cost u := (Lns).nn fun w => (d.gate w).bad_nn u

/-- Changing the input controls the change in root mean mismatch (sec:label). -/
lemma triangle : √(d.cost u) ≤ √(d.cost v)+√(N₂ (u-v)) := by
  have h := (Lns).lift_add (fun w => (d.gate w).bad_move u v)
    (fun w => (d.gate w).bad_nn v) (fun _ => sq_nonnegative _)
  rwa [Draw.const] at h

/-- The cutoff controls mean within-line variance (sec:label). -/
lemma inside : within (d.response u) ≤ h*d.cost u := by
  rw [cost,← Draw.scale,within]
  refine Draw.mono _ fun w => ?_
  rw [← d.uniform w]
  exact (d.gate w).sampled_var _

/-- Control the point function through its distance to the tested array (sec:label). -/
lemma point_cost (f : Point F → ι → ℂ) [CharP F 2] (q : Fintype.card F = 2^18) :
    √(Moving.var (Lns) (meanLine c f)) ≤ ratio*√(dist c f (d.response u)) +
      ratio*√h*√(d.cost u) := by
  refine (point_motion c f (d.response u) q).trans ?_
  rw [mul_add,mul_assoc ratio]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul h_pos.le]; exact sqrt_le_sqrt (d.inside u)) ratio_nn)
end Cloud
end

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open HalfGap.Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Cloud
variable [DecidableEq ι] (d : Cloud F B ι) (u v : ι → ℂ)
variable (D : Point F → ι → ℂ) (U V : Line F → F → ι → ℂ)

/-- Mean squared size of a line and parameter array (eq:cutoff). -/
def size₂ := (Lns).E fun w => (Par).E fun t => N₂ (U w t)

/-- Mean mismatch on the line averages of a point function (eq:cutoff). -/
def projected := (Lns).E fun w => (d.gate w).bad (meanLine c D w)

omit [DecidableEq ι] in
/-- Mean squared size is nonnegative (eq:cutoff). -/
lemma size_nn : 0 ≤ size₂ U := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

/-- Pass from the overall mean to line means at the cost of their variation (eq:cutoff). -/
lemma cost_project :
    √(d.cost ((Pts).mean D)) ≤ √(d.projected c D) + √(Moving.var (Lns) (meanLine c D)) := by
  have k := (Lns).lift_add
    (fun w => (d.gate w).bad_move ((Pts).mean D) (meanLine c D w))
    (fun w => (d.gate w).bad_nn _) (fun _ => sq_nonnegative _)
  have e : (Lns).E (fun w => N₂ ((Pts).mean D - meanLine c D w)) =
      Moving.var (Lns) (meanLine c D) := by
    simp only [Stack.flip_sub ((Pts).mean D)]
    change (Lns).spread (meanLine c D) _ = _
    rw [Draw.spread_eq,mean_line,ip_self,Moving.var,mean_line]
    ring
  rwa [e] at k
variable (e : ∀ w t, D (point c w t) = U w t + V w t + d.response u w t)
  (k : ∀ w t, (d.gate w).test t *ᵥ V w t = V w t)
include e k

/-- Average the line cutoff estimate over all lines (eq:cutoff). -/
lemma projection :
    √(d.projected c D) ≤ √(size₂ U)+√h*√(size₂ V)+h*√(d.cost u) := by
  have a := Draw.Pays.root (Lns)
    (fun w => (Par).nn (fun t => sq_nonnegative (U w t)))
  have b := Draw.Pays.root (Lns)
    (fun w => (Par).nn (fun t => sq_nonnegative (V w t)))
  have f := Draw.Pays.root (Lns) (fun w => (d.gate w).bad_nn u)
  refine ((a.add (b.scale (sqrt_nonneg h))).add (f.scale h_pos.le)).covers
    (fun w => (d.gate w).bad_nn _) (fun w => ?_)
  have l := (d.gate w).cutoff u (U w) (V w) (k w)
  rw [d.uniform] at l
  simp only [meanLine,e,response]
  exact l

/-- Combine the cutoff estimate with centered point incidence (eq:cutoff). -/
theorem cutoff [CharP F 2] (q : Fintype.card F = 2^18) :
    √(d.cost ((Pts).mean D)) ≤ √(size₂ U)+√h*√(size₂ V)+ratio*√(dist c D (d.response u)) +
      (h + ratio*√h)*√(d.cost u) := by
  exact (d.cost_project c D).trans ((add_le_add
    (d.projection c u D U V e k) (d.point_cost c u D q)).trans_eq (by ring))
end Cloud
end

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open HalfGap.Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
variable [DecidableEq F]

/-- Incidence data and the dichotomy between perfect and sparse label matches (sec:directions). -/
structure Design (e : Geometry F) (f : A → Point F → F) : Prop where
  lines : e.lines = through c
  rare : ∀ a w b,
    let x := fun t => point c w t
    let p := rate (Draw.uniform F) (fun t => decide (e.scalar (x t) b = f a (x t)))
    p ≤ h ∨ p = 1
open HalfGap.Codes
open ScalePrice.Wire (evalAt)
variable (s : Fin 17 ↪ F)

def report (a : Label F) := reading s (some a)

theorem design (q : Fintype.card F = 2^18) :
    Design (chart s) (⟨through (chart s),fun z b => scalar s z b.1⟩ : Geometry F)
      (report s) := by
  refine ⟨rfl,?_⟩
  intro a w y
  dsimp only
  have r (t : F) :
      report s a (point (chart s) w t) = evalAt (n:=13) t (answer (some a) w) := by
    rw [report,reading,point,LinearEquiv.apply_symm_apply,predicts]
  have g (t : F) :
      scalar s (point (chart s) w t) y.1 = evalAt (n:=13) t y.1 := by
    simp only [Codes.scalar,point,LinearEquiv.apply_symm_apply,param]
  simp only [rate,r,g,decide_eq_true_eq]
  by_cases e : y.1 = answer (some a) w
  · right; simp only [e,if_true,Draw.const]
  left
  have z := ScalePrice.Wire.collision 13 y.1 (answer (some a) w) e
  rw [q] at z
  simpa only [Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^18 = 262144 by norm_num] using z

end
end MIPStar.GapFormal.HalfGap.Grove
end

/-! The opposite measurement and the local factors. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Euclidean cost bound for a finite family of real components (sec:label). -/
def Costs (x : A → ℝ) (c : ℝ) := √(∑ a, (x a)^2) ≤ c

namespace Costs
variable {u v w : A → ℝ} {r s t : ℝ}

/-- Stack square roots of nonnegative components using their sum (sec:label). -/
lemma root (e : ∀ a, 0 ≤ u a) : Costs (fun a => √(u a)) (√(∑ a, u a)) := by
  simp only [Costs,sq_sqrt (e _),le_refl]

/-- Bound the stacked norm by an upper bound for total squared cost (sec:label). -/
lemma bound (e : ∀ a, 0 ≤ u a) (h : ∑ a, u a ≤ t) :
    Costs (fun a => √(u a)) (√t) := (root e).trans (sqrt_le_sqrt h)

/-- Add component bounds by the Euclidean triangle inequality (sec:label). -/
lemma plus (e : Costs u r) (f : Costs v s) : Costs (fun a => u a + v a) (r+s) := by
  refine (sum_triangle (fun a => sq_nonneg (u a))
    (fun a => sq_nonneg (v a)) ?_).trans (add_le_add e f)
  intro a
  rw [sqrt_sq_eq_abs,sqrt_sq_eq_abs]
  exact sq_le_sq.mpr ((abs_add_le _ _).trans (le_abs_self _))

/-- Scale the stacked bound by a nonnegative factor (sec:label). -/
lemma scale (e : Costs u r) (k : 0 ≤ t) : Costs (fun a => t*u a) (t*r) := by
  rw [Costs]
  simp only [mul_pow,← Finset.mul_sum,sqrt_mul (sq_nonneg _),sqrt_sq k]
  exact mul_le_mul_of_nonneg_left e k

/-- A componentwise cover bounds the square root of the total cost (sec:label). -/
lemma cover (e : Costs v r) (g : ∀ a, 0 ≤ w a) (k : ∀ a, √(w a) ≤ v a) :
    √(∑ a, w a) ≤ r := by
  refine le_trans (sqrt_le_sqrt (sum_le_sum fun a _ => ?_)) e
  exact (sq_sqrt (g a)).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) (k a) 2)
end Costs
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open HalfGap.Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Design
variable (a : A)

/-- Realize the conditional parameter tests using the opposite line measurement (sec:label). -/
def screen (ι : Type) [Fintype ι] [DecidableEq ι] (d : Design c e f)
    (N : Instruments F κ) (a : A) : Cloud F (Reply F) (ι × κ) where
  gate w := {
    p := (Par)
    Q := (Actor.right ι).pvm (N.line w)
    hit t b := decide (e.scalar (point c w t) b = f a (point c w t))
    few := d.rare a w }
  uniform _ := rfl

omit [Fintype A] in
/-- The sampled test equals the lifted point readout on the given line (sec:label). -/
lemma single (w : Line F) (t : F) :
    ((d.screen ι N a).gate w).test t =
      (BR).op (((scan e N).P (point c w t) w).E (f a (point c w t))) := by
  simp only [screen,Gate.test,BridgeWalsh.select,Actor.pvm,scan,HS.coarse,
    BridgeHybrid.group,BridgeHybrid.part,map_sum,decide_eq_true_eq]
  exact sum_congr rfl fun b _ => by split <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- Exchange uniform line and parameter sampling for point and incident line sampling
(sec:label). -/
lemma across (c : Chart F) (G : Point F → Line F → Op ι) :
    mix (Lns).w (fun w => mix (Par).w fun t => G (point c w t) w) =
    mix (Pts).w (fun z => mix (through c z).w (G z)) := by
  ext i j
  apply Complex.ext
  · simp only [m_re]; exact (through_E c fun z w => (G z w i j).re).symm
  · simp only [m_im]; exact (through_E c fun z w => (G z w i j).im).symm

omit [Fintype A] in
/-- Averaging the line matches gives the opposite prediction effect (sec:label). -/
lemma screen_mean :
    mix (Lns).w (fun w => ((d.screen ι N a).gate w).M) =
    (BR).op (prediction (scan e N) f a) := by
  change mix (Lns).w (fun w => mix (Par).w (fun t => ((d.screen ι N a).gate w).test t)) = _
  simp only [single,Actor.mix_op]
  rw [across c (G:=fun x w => ((scan e N).P x w).E (f a x))]
  simp only [prediction,scan,d.lines]
  rfl

omit [Fintype A] in
/-- The line mismatch cost is the pairing with opposite prediction failure (sec:label). -/
lemma screen_cost :
    (d.screen ι N a).cost v = pair v 1 (missLabel (scan e N) f a) := by
  have g := m_ip (Lns) (fun w => ((d.screen ι N a).gate w).J) v v
  rw [show (d.screen ι N a).cost v = _ from g.symm]
  simp only [Gate.J,m_sub,m_const,screen_mean,missLabel]
  change _ = RI v ((BR).op (1 - prediction (scan e N) f a) *ᵥ v)
  rw [map_sub,map_one]
end Design
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open HalfGap.Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Apply a local label factor on the first tensor component (sec:label). -/
def weight (X : Op ι) := (AL).op X *ᵥ v

/-- Transfer the factor into the left side of a tensor pairing (sec:label). -/
lemma weighted_pair (X : Op ι) (Y : Op κ) : pair (weight v X) 1 Y = pair v (Bridge.gram X) Y := by
  change pair ((X ⊗ₖ (1:Op κ)) *ᵥ v) 1 Y = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]; rfl

/-- Compute the squared weighted norm using the Gram operator (sec:label). -/
lemma weighted_sq (X : Op ι) : N₂ (weight v X) = pair v (Bridge.gram X) 1 := by
  rw [← pair_one,weighted_pair]

/-- A right operator passes through a left weight (sec:label). -/
lemma swap_weight (X : Op ι) (Y : Op κ) :
    (BR).op Y *ᵥ weight v X = weight ((BR).op Y *ᵥ v) X := by
  rw [weight,weight,mulVec_mulVec,mulVec_mulVec,(Actor.apart X Y).eq]

/-- Control total movement between the two label weights by failure (sec:label). -/
lemma total_move :
    ∑ a, N₂ (weight v (m.U a) - weight v (m.E a)) ≤ pair v m.failure 1 := by
  have p (X Y : Op ι) : weight v X - weight v Y = weight v (X-Y) := by
    rw [weight,weight,weight,map_sub,sub_mulVec]
  simp only [p,weighted_sq,← pair_sum_l]
  exact pair_le_l v m.gram_move zero_le_one

/-- Mismatch of the opposite readout after weighting by a label factor (sec:label). -/
def miss (T : A → Op ι) (a : A) :=
  (d.screen ι N a).cost (weight v (T a))

omit [Fintype A] in
/-- Each weighted mismatch is nonnegative (sec:label). -/
lemma miss_nn (T : A → Op ι) (a : A) :
    0 ≤ miss v d N T a := Cloud.nonneg _ _

/-- The successful weights recover the total prediction error (sec:label). -/
lemma actual_bad :
    ∑ a, miss v d N m.E a = badPred v m (scan e N) := by
  simp only [miss,Design.screen_cost,weighted_pair,Player.gram_E,badPred]

/-- Pass from successful to unweighted label factors at a cost of root failure (sec:label). -/
theorem transfer :
    √(∑ a, miss v d N m.U a) ≤ √(badPred v m (scan e N)) + √(pair v m.failure 1) := by
  rw [← actual_bad v d M N m]
  exact ((Costs.root (miss_nn v d N m.E)).plus (Costs.bound
    (fun a => sq_nonnegative _) (total_move v M m))).cover (miss_nn v d N m.U)
    (fun a => Cloud.triangle _ _ _)

end
end MIPStar.GapFormal.HalfGap.Grove
end
