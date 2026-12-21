import Connes.GapFormal.PromptVariance

/-! Dinur/paper/costdecode.tex eq:cutoff. One line measurement
and its family of commuting scalar matches over the hidden parameter. -/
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
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

section

/-- Maximum nontrivial match rate for a degree fourteen line test. -/
def h := (14/262144:ℝ)
/-- The match cutoff is positive. -/
lemma h_pos : 0 < h := by norm_num [h]

/-- Probability that a Boolean test accepts. -/
def rate (p : Draw A) (t : A → Bool) := p.E fun a => if t a then 1 else 0

/-- Per full answer, the report is either identical or matches on a fraction at most τ of the
parameters. The same estimates apply to the degree 14 and 459 cutoffs. -/
structure Gate (A B ι : Type) (τ : ℝ) [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] where
  p : Draw A
  Q : Projectors B ι
  hit : A → B → Bool
  few : ∀ b, rate p (fun a => hit a b) ≤ τ ∨ rate p (fun a => hit a b) = 1

namespace Gate
variable [DecidableEq ι] {τ : ℝ} (d : Gate A B ι τ)

/-- Probability of matching a fixed line answer. -/
def prob (b : B) := rate d.p (fun a => d.hit a b)
/-- Projector onto line answers matching at a given parameter. -/
def test (a : A) := BridgeWalsh.select d.Q (d.hit a)
/-- Mean match operator on a line. -/
def M := mix d.p.w d.test
/-- Mean mismatch operator on a line. -/
def J := 1-d.M
/-- Mismatch cost on a vector. -/
def bad (u : ι → ℂ) := ip u (d.J *ᵥ u)

/-- Each parameter test is an orthogonal projector. -/
lemma orth (a : A) : Orth (d.test a) :=
  ⟨select_star d.Q (d.hit a),select_proj d.Q (d.hit a)⟩
/-- The mean match is positive. -/
lemma M_pos : 0 ≤ d.M := mix_nn d.p.pos _ fun a => proj_pos (d.orth a)
/-- The mean match is at most the identity. -/
lemma M_le : d.M ≤ 1 := mix_le d.p.pos d.p.total _ fun a => proj_le (d.orth a)
/-- The mean mismatch is positive. -/
lemma J_pos : 0 ≤ d.J := sub_nonneg.mpr d.M_le
/-- The mean mismatch is at most the identity. -/
lemma J_le : d.J ≤ 1 := sub_le_self _ d.M_pos
/-- Mismatch cost is nonnegative. -/
lemma bad_nn (u : ι → ℂ) : 0 ≤ d.bad u := ip_pos d.J_pos _
/-- Mismatch cost is at most the squared norm. -/
lemma bad_le (u : ι → ℂ) : d.bad u ≤ N₂ u :=
  (to_forms d.J_le u).trans_eq (by rw [one_mulVec,ip_self])

/-- The mean match acts on each answer projector by its match probability. -/
lemma apply_Q (b : B) : d.M*d.Q.E b = d.prob b • d.Q.E b := by
  rw [M,← m_right,prob,rate,← m_point]
  refine m_cong _ fun a => ?_
  rw [test,select_apply]
  split <;> simp

/-- The same action holds with the answer projector on the left. -/
lemma Q_M (b : B) : d.Q.E b*d.M = d.prob b • d.Q.E b := by
  have e := congrArg Matrix.conjTranspose (d.apply_Q b)
  simpa only [conjTranspose_mul,(d.Q.pos b).posSemidef.isHermitian.eq,
    d.M_pos.posSemidef.isHermitian.eq,conjTranspose_smul,star_trivial] using e

/-- Every match probability is nonnegative. -/
lemma prob_nn (b : B) : 0 ≤ d.prob b := by
  unfold prob rate
  exact d.p.nn fun a => by split <;> simp

/-- Every match probability is at most one. -/
lemma prob_le (b : B) : d.prob b ≤ 1 := by
  rw [prob,rate]
  exact (d.p.mono (g:=fun _ => (1:ℝ)) fun a => by split <;> simp).trans_eq (d.p.const _)

/-- Expand mismatch cost in the line answer subspaces. -/
lemma bad_eq (u : ι → ℂ) :
    d.bad u = ∑ b, (1-d.prob b)*N₂ (d.Q.E b *ᵥ u) := by
  have e : d.J = ∑ b, (1-d.prob b) • d.Q.E b := by
    conv_lhs => rw [← Matrix.mul_one d.J,← d.Q.sum,Matrix.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [J,Matrix.sub_mul,Matrix.one_mul,apply_Q,sub_smul,one_smul]
  simp only [bad,e,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r,energy u (HS.orth _ _)]

end Gate

end

/-! Dinur/paper/costdecode.tex. Spectral gap for the conditional
line match and the within-line variance (sec:label). -/
namespace Gate

variable [DecidableEq ι] {τ : ℝ} (d : Gate A B ι τ) (u v : ι → ℂ)

/-- Resolve the mean vector into the individual answer spaces. -/
lemma on_mean (b : B) :
    d.Q.E b *ᵥ (d.M *ᵥ u) = d.prob b • (d.Q.E b *ᵥ u) := by
  rw [mulVec_mulVec,Q_M,smul_mulVec]

/-- Applying the mean match reduces mismatch by the squared cutoff. -/
lemma missed_mean : d.bad (d.M *ᵥ u) ≤ τ^2*d.bad u := by
  simp only [bad_eq,on_mean,sq_scale,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rcases (show d.prob b ≤ τ ∨ d.prob b = 1 from d.few b) with e|e
  · rw [← mul_assoc,← mul_assoc,mul_comm (τ^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d.prob_nn b) e 2)
        (sub_nonneg.mpr (d.prob_le b))) (sq_nonnegative _)
  · simp [e]

/-- Expand the acceptance form by answer probabilities. -/
lemma accepted :
    ip u (d.M *ᵥ u) = ∑ b, d.prob b*N₂ (d.Q.E b *ᵥ u) := by
  have e := d.bad_eq u
  rw [bad,J,sub_mulVec,one_mulVec,ip_sub_r,ip_self] at e
  simp only [sub_mul,one_mul,sum_sub_distrib,Leakage.resolve] at e
  linarith only [e]

/-- Vector obtained by testing one sampled parameter. -/
def sampled (a : A) := d.test a *ᵥ u

/-- The mean of the tested vectors is the mean operator applied to the input. -/
lemma expected : d.p.mean (d.sampled u) = d.M *ᵥ u := (apply_mix ..).symm

/-- The within-line variance costs at most the cutoff times mismatch. -/
lemma sampled_var : var d.p (d.sampled u) ≤ τ*d.bad u := by
  have e : d.p.E (fun a => N₂ (d.sampled u a)) = ip u (d.M *ᵥ u) := by
    simp only [M,m_ip,sampled,energy u (d.orth _)]
  rw [var,e,expected,accepted,← Leakage.resolve d.Q (d.M *ᵥ u),bad_eq]
  simp only [on_mean,sq_scale,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← sub_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonnegative _)
  rcases (show d.prob b ≤ τ ∨ d.prob b = 1 from d.few b) with k|k
  · nlinarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (d.prob_le b))]
  · simp [k]

end Gate

/-! The array supported
on the readout hit incurs only √h after projection and averaging. -/
section

/-- Bound the squared norm of a mean by support probability times mean energy. -/
lemma sparse_mean (p : Draw A) (t : A → Bool) (u : A → ι → ℂ)
    (e : ∀ a, t a = false → u a = 0) :
    N₂ (p.mean u) ≤ rate p t * p.E (fun a => N₂ (u a)) := by
  let f : A → ℝ := fun a => if t a then 1 else 0
  let m := p.mean u
  have g (a) : 0 ≤ f a := by unfold f; split <;> simp
  have k (a) : ip m (u a) ≤ √(f a*N₂ m)*√(N₂ (u a)) := by
    rw [← sqrt_mul (mul_nonneg (g _) (sq_nonnegative _))]
    apply le_sqrt_of_sq_le
    cases ht : t a
    · simp [e a ht,ip,BridgeJoin.sq]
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
variable [DecidableEq ι] (d : Gate A B ι h) (u : A → ι → ℂ)

/-- An unmatched answer component vanishes on a supported array. -/
lemma off (e : ∀ a, d.test a *ᵥ u a = u a) (b : B) (a : A) (k : d.hit a b = false) :
    d.Q.E b *ᵥ u a = 0 := by
  have g := congrArg Matrix.conjTranspose (select_apply d.Q (d.hit a) b)
  rw [if_neg (by simp [k]),conjTranspose_zero,conjTranspose_mul,
    (d.Q.pos b).posSemidef.isHermitian.eq,select_star] at g
  rw [← e a,mulVec_mulVec,test,g,zero_mulVec]

/-- The mismatch of a supported mean costs at most the cutoff times its energy. -/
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

/-! Dinur/paper/costdecode.tex and costgrove.tex. Triangle
inequality in the line mismatch seminorm and the active inner product (sec:label). -/
namespace Gate

variable [DecidableEq ι] {τ : ℝ} (d : Gate A B ι τ) (u v : ι → ℂ)

/-- The square root of mismatch satisfies the triangle inequality. -/
lemma bad_add :
    √(d.bad (u+v)) ≤ √(d.bad u) + √(d.bad v) := by
  have g (w : ι → ℂ) : d.bad w = N₂ (root d.J_pos *ᵥ w) := by
    rw [sq_gram,Bridge.gram,root_star,root_sq]; rfl
  rw [g,g,g,mulVec_add]
  exact sqrt_le_iff.mpr ⟨by positivity,Stack.vector_add _ _⟩

/-- Moving the input changes root mismatch by at most its distance. -/
lemma bad_move :
    √(d.bad u) ≤ √(d.bad v) + √(N₂ (u-v)) := by
  have k := d.bad_add v (u-v)
  rw [add_sub_cancel] at k
  exact k.trans (add_le_add le_rfl (sqrt_le_sqrt (d.bad_le _)))

/-- Separate the active mismatch into an inner product and a cutoff error. -/
lemma active (nn : 0 ≤ τ) :
    d.bad v ≤ ip (d.J *ᵥ v) (v-d.M *ᵥ u) + τ*√(d.bad v)*√(d.bad u) := by
  have b := le_sqrt_of_sq_le (cauchy (root d.J_pos *ᵥ v)
    (root d.J_pos *ᵥ (d.M *ᵥ u)))
  rw [sqrt_mul (sq_nonnegative _),ip_adj,root_star,mulVec_mulVec,root_sq,
    sq_gram,sq_gram,Bridge.gram,root_star,root_sq] at b
  have k := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (d.missed_mean u))
    (sqrt_nonneg (d.bad v))
  rw [sqrt_mul (sq_nonneg _),sqrt_sq nn] at k
  rw [ip_adj,d.J_pos.posSemidef.isHermitian.eq,mulVec_sub,ip_sub_r]
  unfold bad at *
  linarith only [b,k]

end Gate

namespace Gate
variable [DecidableEq ι] (d : Gate A B ι h) (u : ι → ℂ)

/-- Bound mismatch after averaging a decomposition into matched and error terms. -/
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

/-! The mass and two variances of
an array of matches for a fixed label under uniform line sampling (sec:label). -/
open Curve

section
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

/-- Uniformly parameterized line tests with a common collision bound.
The index and parameter sets can vary between the two line geometries. -/
structure Cloud (L T B ι : Type) (τ : ℝ) [Fintype L] [Fintype T] [Nonempty T]
    [Fintype B] [Fintype ι] [DecidableEq ι] where
  gate : L → Gate T B ι τ
  uniform : ∀ w, (gate w).p = (Draw.uniform T)

namespace Cloud
variable [DecidableEq ι] {τ : ℝ} (d : Cloud L T B ι τ) (u v : ι → ℂ)

/-- Array of tested vectors indexed by line and parameter. -/
def response (w : L) := (d.gate w).sampled u
/-- Mean mismatch cost over uniform lines. -/
def cost := (Lns).E fun w => (d.gate w).bad u
/-- Mean tested vector on a specified line. -/
def meanHit (w : L) := (d.gate w).M *ᵥ u
/-- Grand mean of the tested vectors. -/
def overall := (Lns).mean (d.meanHit u)
/-- Variance of the tested line means. -/
def variation := var (Lns) (d.meanHit u)

/-- The mean mismatch cost is nonnegative. -/
lemma nonneg : 0 ≤ d.cost u := (Lns).nn fun w => (d.gate w).bad_nn u

/-- Changing the input controls the change in root mean mismatch. -/
lemma triangle : √(d.cost u) ≤ √(d.cost v)+√(N₂ (u-v)) := by
  have h := (Lns).lift_add (fun w => (d.gate w).bad_move u v)
    (fun w => (d.gate w).bad_nn v) (fun _ => sq_nonnegative _)
  rwa [Draw.const] at h

omit [Nonempty L] in
/-- A parameter average gives the line mean. -/
lemma avg (w : L) : (Par).mean (d.response u w) = d.meanHit u w :=
  (d.uniform w) ▸ (d.gate w).expected u

/-- The cutoff controls mean within-line variance. -/
lemma inside : within (d.response u) ≤ τ*d.cost u := by
  rw [cost,← Draw.scale,within]
  refine Draw.mono _ fun w => ?_
  rw [← d.uniform w]
  exact (d.gate w).sampled_var _

/-- Between-line variance is the variation of the mean hits. -/
lemma outside : between (d.response u) = d.variation u := by
  simp only [between,avg,variation]

/-- Control the point data through their distance to the tested array. -/
lemma point_cost (nn : 0 ≤ τ) (Z : L → T → ι → ℂ) (q : √(between Z) ≤ ratio*√(within Z)) :
    √(between Z) ≤ ratio*√(dist Z (d.response u)) + ratio*√τ*√(d.cost u) := by
  refine (point_motion Z (d.response u) q).trans ?_
  rw [mul_add,mul_assoc ratio]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul nn]; exact sqrt_le_sqrt (d.inside u)) ratio_nn)

/-- Use the point comparison to control variation of tested line means. -/
lemma line_cost (nn : 0 ≤ τ) (Z : L → T → ι → ℂ) (q : √(between Z) ≤ ratio*√(within Z)) :
    √(d.variation u) ≤ (1+ratio)*√(dist Z (d.response u)) + ratio*√τ*√(d.cost u) := by
  rw [← d.outside,mul_assoc ratio]
  exact (line_motion Z _ q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul nn]; exact sqrt_le_sqrt (d.inside u)) ratio_nn))

/-! Dinur/paper/costgrove.tex eq:largeractive. Different Young
weights on the constant part and on the centered part. -/

omit [DecidableEq ι] in
/-- Use different quadratic bounds on the mean and centered inner products. -/
lemma split_inner (p : Draw A) (X Y : A → ι → ℂ) :
    2*p.E (fun a => ip (X a) (Y a)) ≤
      p.E (fun a => N₂ (X a)) + N₂ (p.mean Y) + var p X + var p Y/2 := by
  have h := p.jensen (fun a => X a - (1/2:ℝ) • Y a)
  have c : p.mean (fun a => (1/2:ℝ) • Y a) = (1/2:ℝ) • p.mean Y := by
    simp only [Draw.mean,Finset.smul_sum]
    exact sum_congr rfl fun a _ => smul_comm _ _ _
  rw [mean_diff,c] at h
  simp only [sq_sub,sq_scale,ip_smul_r,Draw.sub,Draw.add,Draw.scale] at h
  unfold var
  linarith only [h,sq_nonnegative (p.mean X - p.mean Y) |>.trans_eq (sq_sub _ _)]

omit [DecidableEq ι] in
/-- Subtracting a random vector from a constant preserves variance. -/
lemma var_sub (p : Draw A) (X : A → ι → ℂ) (x : ι → ℂ) :
    var p (fun a => x-X a) = var p X := by
  simp only [var,mean_diff,mean_const,sq_sub,Draw.sub,Draw.add,Draw.const,
    Draw.scale,← Draw.mean_ip]
  ring

/-- Difference from the mean tested vector on each line. -/
def residual (w : L) := v - d.meanHit u w
/-- Squared distance from the overall tested mean. -/
def drift := N₂ (v-d.overall u)

/-- Bound the residual inner product using drift and both line variances. -/
lemma weighted_inner :
    2*(Lns).E (fun w => ip (d.residual v v w) (d.residual u v w)) ≤
    d.cost v + d.drift u v + d.variation v + d.variation u/2 := by
  have g := split_inner (Lns) (d.residual v v) (d.residual u v)
  unfold residual at g
  simp only [var_sub,mean_diff,mean_const] at g
  refine g.trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  refine Draw.mono _ fun w => ?_
  have t := Leakage.effect v (d.gate w).J_pos (d.gate w).J_le
  rw [Gate.J,sub_mulVec,one_mulVec] at t
  rw [Gate.bad,Gate.J,sub_mulVec,one_mulVec]
  exact t

/-- Bound active cost by drift, line variances and the cutoff correction. -/
theorem active (nn : 0 ≤ τ) :
    d.cost v ≤ d.drift u v + d.variation v + d.variation u/2 +
      2*τ*√(d.cost v)*√(d.cost u) := by
  have e := (Lns).mono fun w => (d.gate w).active u v nn
  have a := (Lns).cs (fun w => (d.gate w).bad_nn v) (fun w => (d.gate w).bad_nn u)
    (fun _ => le_rfl)
  have k := mul_le_mul_of_nonneg_left a nn
  have b := d.weighted_inner u v
  simp only [mul_assoc,Draw.add,Draw.scale,Gate.J,sub_mulVec,one_mulVec] at e
  unfold residual meanHit at b
  unfold cost at b ⊢
  linarith only [e,k,b]

end Cloud

end

variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-! Average one line bound
and use incidence only on the point function, for each fixed label. -/
namespace Cloud

variable [DecidableEq ι] (d : Cloud (Line F) F B ι h) (u v : ι → ℂ)

section
variable (D : Point F → ι → ℂ) (U V : Line F → F → ι → ℂ)

/-- Mean squared size of a line and parameter array. -/
def size₂ := (Lns).E fun w => (Par).E fun t => N₂ (U w t)
/-- Mean mismatch on the line averages of a point function. -/
def projected := (Lns).E fun w => (d.gate w).bad (meanLine c D w)

omit [DecidableEq ι] in
/-- Mean squared size is nonnegative. -/
lemma size_nn : 0 ≤ size₂ U := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

/-- Pass from the overall mean to line means at the cost of their variation. -/
lemma cost_project :
    √(d.cost ((Pts).mean D)) ≤ √(d.projected c D) + √(var (Lns) (meanLine c D)) := by
  have k := (Lns).lift_add
    (fun w => (d.gate w).bad_move ((Pts).mean D) (meanLine c D w))
    (fun w => (d.gate w).bad_nn _) (fun _ => sq_nonnegative _)
  have e : (Lns).E (fun w => N₂ ((Pts).mean D - meanLine c D w)) =
      var (Lns) (meanLine c D) := by
    simp only [Stack.flip_sub ((Pts).mean D)]
    change (Lns).spread (meanLine c D) _ = _
    rw [Draw.spread_eq,mean_line,ip_self,var,mean_line]
    ring
  rwa [e] at k

variable (e : ∀ w t, D (point c w t) = U w t + V w t + d.response u w t)
  (k : ∀ w t, (d.gate w).test t *ᵥ V w t = V w t)
include e k

/-- Average the line cutoff estimate over all lines. -/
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

/-- Combine the cutoff estimate with centered point incidence. -/
theorem cutoff [CharP F 2] (q : Fintype.card F = 2^18) :
    √(d.cost ((Pts).mean D)) ≤ √(size₂ U)+√h*√(size₂ V)+ratio*√(dist (fun w t => D (point c w t)) (d.response u)) +
      (h + ratio*√h)*√(d.cost u) := by
  exact (d.cost_project c D).trans ((add_le_add
    (d.projection c u D U V e k)
      (d.point_cost u h_pos.le (fun w t => D (point c w t)) (centered_along c q D))).trans_eq (by ring))

end

end Cloud

end Grove
end MIPStar.GapFormal.ScalePrice
