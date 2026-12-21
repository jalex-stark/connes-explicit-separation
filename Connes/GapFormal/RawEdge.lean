import Connes.GapFormal.RawTravel

/-! costgrove.tex eq:largeractive. Spectral gate for degree 459. -/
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

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real

section

/-- The raw collision rate is positive. -/
lemma err_pos : 0 < err := by norm_num [err]

/-- Per full answer, the report is either identical or matches on a fraction at most err of the
parameters. -/
structure Gate (A B ι : Type) [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] where
  p : Draw A
  Q : Projectors B ι
  hit : A → B → Bool
  few : ∀ b, Grove.rate p (fun a => hit a b) ≤ err ∨ Grove.rate p (fun a => hit a b) = 1

namespace Gate
variable (d : Gate A B ι)

/-- Probability of matching a given raw answer. -/
def prob (b : B) := Grove.rate d.p (fun a => d.hit a b)
/-- Projector onto raw answers matching the parameter test. -/
def test (a : A) := BridgeWalsh.select d.Q (d.hit a)
/-- Mean raw match operator. -/
def M := mix d.p.w d.test
/-- Complementary mismatch operator. -/
def J := 1-d.M
/-- Raw mismatch form on a vector. -/
def bad (u : ι → ℂ) := ip u (d.J *ᵥ u)

/-- A raw parameter test is an orthogonal projector. -/
lemma orth (a : A) : Orth (d.test a) :=
  ⟨select_star d.Q (d.hit a),select_proj d.Q (d.hit a)⟩
/-- The raw mean match is positive. -/
lemma M_pos : 0 ≤ d.M := mix_nn d.p.pos _ fun a => proj_pos (d.orth a)
/-- The raw mean match is at most the identity. -/
lemma M_le : d.M ≤ 1 := mix_le d.p.pos d.p.total _ fun a => proj_le (d.orth a)
/-- The raw mismatch operator is positive. -/
lemma J_pos : 0 ≤ d.J := sub_nonneg.mpr d.M_le
/-- The raw mismatch operator is at most the identity. -/
lemma J_le : d.J ≤ 1 := sub_le_self _ d.M_pos
/-- Raw mismatch cost is nonnegative. -/
lemma bad_nn (u : ι → ℂ) : 0 ≤ d.bad u := ip_pos d.J_pos _
/-- Raw mismatch is bounded by the vector's squared norm. -/
lemma bad_le (u : ι → ℂ) : d.bad u ≤ N₂ u :=
  (to_forms d.J_le u).trans_eq (by rw [one_mulVec,ip_self])

/-- The mean match acts by the answer's hit probability on each block. -/
lemma apply_Q (b : B) : d.M*d.Q.E b = d.prob b • d.Q.E b := by
  rw [M,← m_right,prob,Grove.rate,← m_point]
  refine m_cong _ fun a => ?_
  rw [test,select_apply]
  split <;> simp

/-- The left block action has the same scalar. -/
lemma Q_M (b : B) : d.Q.E b*d.M = d.prob b • d.Q.E b := by
  have e := congrArg Matrix.conjTranspose (d.apply_Q b)
  simpa only [conjTranspose_mul,(d.Q.pos b).posSemidef.isHermitian.eq,
    d.M_pos.posSemidef.isHermitian.eq,conjTranspose_smul,star_trivial] using e

/-- The hit probability is nonnegative. -/
lemma prob_nn (b : B) : 0 ≤ d.prob b := by
  unfold prob Grove.rate
  exact d.p.nn fun a => by split <;> simp

/-- The hit probability is at most one. -/
lemma prob_le (b : B) : d.prob b ≤ 1 := by
  rw [prob,Grove.rate]
  exact (d.p.mono (g:=fun _ => (1:ℝ)) fun a => by split <;> simp).trans_eq (d.p.const _)

/-- Resolve raw mismatch into the individual answer contributions. -/
lemma bad_eq (u : ι → ℂ) :
    d.bad u = ∑ b, (1-d.prob b)*N₂ (d.Q.E b *ᵥ u) := by
  have e : d.J = ∑ b, (1-d.prob b) • d.Q.E b := by
    conv_lhs => rw [← Matrix.mul_one d.J,← d.Q.sum,Matrix.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [J,Matrix.sub_mul,Matrix.one_mul,apply_Q,sub_smul,one_smul]
  simp only [bad,e,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r,Leakage.energy u (HS.orth _ _)]

variable (u : ι → ℂ)

/-- Compute an answer component of the mean matched vector. -/
lemma on_mean (b : B) :
    d.Q.E b *ᵥ (d.M *ᵥ u) = d.prob b • (d.Q.E b *ᵥ u) := by
  rw [mulVec_mulVec,Q_M,smul_mulVec]

/-- Applying the mean match reduces mismatch by the squared raw cutoff. -/
lemma missed_mean : d.bad (d.M *ᵥ u) ≤ err^2*d.bad u := by
  simp only [bad_eq,on_mean,sq_scale,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rcases (show d.prob b ≤ err ∨ d.prob b = 1 from d.few b) with e|e
  · rw [← mul_assoc,← mul_assoc,mul_comm (err^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d.prob_nn b) e 2)
        (sub_nonneg.mpr (d.prob_le b))) (sq_nonnegative _)
  · simp [e]

/-- Compute the accepted mass from the individual answer probabilities. -/
lemma accepted :
    ip u (d.M *ᵥ u) = ∑ b, d.prob b*N₂ (d.Q.E b *ᵥ u) := by
  have e := d.bad_eq u
  rw [bad,J,sub_mulVec,one_mulVec,ip_sub_r,ip_self] at e
  simp only [sub_mul,one_mul,sum_sub_distrib,Leakage.resolve] at e
  linarith only [e]

/-- Result of the raw parameter test on the input vector. -/
def sampled (a : A) := d.test a *ᵥ u

/-- Averaging the sampled vectors applies the mean match. -/
lemma expected : d.p.mean (d.sampled u) = d.M *ᵥ u := (apply_mix ..).symm

/-- The within-line variance costs at most the raw cutoff times mismatch. -/
lemma sampled_var : var d.p (d.sampled u) ≤ err*d.bad u := by
  have e : d.p.E (fun a => N₂ (d.sampled u a)) = ip u (d.M *ᵥ u) := by
    simp only [M,m_ip,sampled,Leakage.energy u (d.orth _)]
  rw [var,e,expected,accepted,← Leakage.resolve d.Q (d.M *ᵥ u),bad_eq]
  simp only [on_mean,sq_scale,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← sub_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonnegative _)
  rcases (show d.prob b ≤ err ∨ d.prob b = 1 from d.few b) with k|k
  · nlinarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (d.prob_le b))]
  · simp [k]

variable (v : ι → ℂ)
/-- The root mismatch is subadditive. -/
lemma bad_add :
    √(d.bad (u+v)) ≤ √(d.bad u) + √(d.bad v) := by
  have g (w : ι → ℂ) : d.bad w = N₂ (root d.J_pos *ᵥ w) := by
    rw [sq_gram,Bridge.gram,root_star,root_sq]; rfl
  rw [g,g,g,mulVec_add]
  exact sqrt_le_iff.mpr ⟨by positivity,Stack.vector_add _ _⟩

/-- Moving a vector changes root mismatch by at most its displacement. -/
lemma bad_move :
    √(d.bad u) ≤ √(d.bad v) + √(N₂ (u-v)) := by
  have k := d.bad_add v (u-v)
  rw [add_sub_cancel] at k
  exact k.trans (add_le_add le_rfl (sqrt_le_sqrt (d.bad_le _)))

/-- Keep the active inner product term with the raw cutoff correction. -/
lemma active :
    d.bad v ≤ ip (d.J *ᵥ v) (v-d.M *ᵥ u) + err*√(d.bad v)*√(d.bad u) := by
  have b := le_sqrt_of_sq_le (cauchy (root d.J_pos *ᵥ v)
    (root d.J_pos *ᵥ (d.M *ᵥ u)))
  rw [sqrt_mul (sq_nonnegative _),ip_adj,root_star,mulVec_mulVec,root_sq,
    sq_gram,sq_gram,Bridge.gram,root_star,root_sq] at b
  have k := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (d.missed_mean u))
    (sqrt_nonneg (d.bad v))
  rw [sqrt_mul (sq_nonneg _),sqrt_sq err_pos.le] at k
  rw [ip_adj,d.J_pos.posSemidef.isHermitian.eq,mulVec_sub,ip_sub_r]
  unfold bad at *
  linarith only [b,k]

end Gate

end

/-! Keep the terminal ratio and widen the active component. -/

/-- Incidence correction at the raw collision rate. -/
def tipEdge := ratio*√err
/-- Active cutoff after completing the raw quadratic. -/
def tip := err + √(err^2 + 3/2*tipEdge^2)

/-- The incidence correction is nonnegative. -/
lemma tipEdge_nn : 0 ≤ tipEdge := mul_nonneg ratio_nn (sqrt_nonneg _)
/-- Combine both raw variation bounds with the retained mass. -/
lemma pack_two {x y a b n D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D)
    (ex : √x ≤ (1+ratio)*√a+tipEdge*D) (ey : √y ≤ (1+ratio)*√b+tipEdge*D)
    (hu : 51/100*(b/2+a) ≤ n) :
    x+y/2 ≤ (√(2*n)+√(3/2)*tipEdge*D)^2 := by
  have r := ratio_nn
  have e := tipEdge_nn
  have a' := (sq_sqrt hx).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) ex 2)
  have b' := (sq_sqrt hy).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) ey 2)
  have p : (1+ratio)*√(a+b/2) ≤ √(2*n) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [hu,mul_le_mul_of_nonneg_right ratio_cap (show 0 ≤ a+b/2 by positivity)]
  have g := (mul_le_mul_of_nonneg_left (root_split ha hb)
    (show 0 ≤ 1+ratio by positivity))
  have i : 0 ≤ n := le_trans (by positivity) hu
  rw [add_sq,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),sq_sqrt (by positivity)]
  have k : (1+ratio)*(√a+√b/2) ≤ √(3/2)*√(2*n) :=
    g.trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left p (sqrt_nonneg _))
  rw [add_sq,mul_pow,sq_sqrt ha] at a'
  rw [add_sq,mul_pow,sq_sqrt hb] at b'
  linarith only [a',b',mul_le_mul_of_nonneg_right k (mul_nonneg e hd), hu,
    mul_le_mul_of_nonneg_right ratio_cap (show 0 ≤ a+b/2 by positivity)]
/-- Solve the active quadratic for the root loss. -/
lemma act_root {l n D g : ℝ} (p : 0 ≤ l) (a : 0 ≤ n) (b : 0 ≤ D) (c : 0 ≤ g)
    (e : l ≤ g+(√(2*n)+√(3/2)*tipEdge*D)^2+2*err*√l*D) :
    √l ≤ √(g + 2*n) + tip*D := by
  let t := √(err^2+3/2*tipEdge^2)
  have ep := tipEdge_nn
  have hp := err_pos
  have ht : 0 ≤ t := sqrt_nonneg _
  have y : √(3/2)*tipEdge ≤ t := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by norm_num)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have f := mul_le_mul (sqrt_le_sqrt (le_add_of_nonneg_left c : 2*n ≤ g+2*n)) y
    (by positivity) (sqrt_nonneg _)
  suffices r : √l - err*D ≤ √(g+2*n)+t*D by
    unfold tip
    unfold t at r
    linarith only [r]
  apply le_of_sq_le_sq _ (by positivity)
  unfold t
  rw [sub_sq,sq_sqrt p,add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity)]
  rw [add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by norm_num)] at e
  unfold t at f
  linarith only [e,mul_le_mul_of_nonneg_right f b]

/-- The resulting cutoff is nonnegative. -/
lemma tip_nn : 0 ≤ tip := add_nonneg err_pos.le (sqrt_nonneg _)

/-- The raw feedback slope covers the cutoff. -/
lemma tip_cap : tip ≤ slope := by
  rw [tip,← le_sub_iff_add_le',sqrt_le_iff,tipEdge,mul_pow,
    sq_sqrt err_pos.le,ratio,sq_sqrt (by norm_num [W.s₀])]
  norm_num [err,W.s₀,slope]

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
