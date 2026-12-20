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

/-- Maximum nontrivial match rate for a degree fourteen line test (eq:cutoff). -/
def h := (14/262144:ℝ)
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
def bad (u : ι → ℂ) := ip u (d.J *ᵥ u)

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
lemma bad_nn (u : ι → ℂ) : 0 ≤ d.bad u := ip_pos d.J_pos _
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
#print axioms Gate.apply_Q
#print axioms Gate.bad_eq
end Grove
end MIPStar.GapFormal.ScalePrice
