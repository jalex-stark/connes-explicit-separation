import Connes.GapFormal.QuadSum

/-! costpower.tex eq:quadratic. Sum over the exposed labels of the players. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {O I J X Y A B U V K ι κ : Type}
  [Fintype I] [Fintype J] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype U] [Fintype V] [Fintype K] [DecidableEq K]
  (p : Draw I) (q : Draw J) (v : ι × κ → ℂ) (P : I → POVM U ι) (Q : J → POVM V κ)
  (s : U → K) (t : V → K)


/-- Effect for a common summary at an address (eq:quadratic). -/
def coarse (k : K) (i : I) := group (P i).E s k

omit [Fintype I] [Fintype K] in
/-- Each exposed tag effect is positive (eq:quadratic). -/
lemma pos (k : K) (i : I) : 0 ≤ coarse P s k i :=
  group_pos (fun u => ((P i).posSemidef u).nonneg) _ _

omit [Fintype I] in
/-- The tag effects sum to the identity (eq:quadratic). -/
lemma total (i : I) : ∑ k, coarse P s k i = 1 :=
  (group_sum _ _).trans (P i).sum_eq_one

omit [Fintype I] in
/-- Each tag effect is bounded by the identity (eq:quadratic). -/
lemma below (k : K) (i : I) : coarse P s k i ≤ 1 :=
  (single_le_sum (f := fun l => coarse P s l i) (fun l _ => pos P s l i)
    (mem_univ k)).trans_eq (total P s i)

/-- The mean tag effects still sum to the identity (eq:quadratic). -/
lemma mean_total : ∑ k, mix p.w (coarse P s k) = 1 := by
  rw [mix_sum]
  simp only [total,m_const]

/-- Pairing against an independently chosen pair of addresses (eq:quadratic). -/
def prob (f : I → J → U → V → ℝ) :=
  p.E fun i => q.E fun j => ∑ u, ∑ b, f i j u b * pair v ((P i).E u) ((Q j).E b)

/-- Pair the matching tag means to compute the probability of passing (eq:quadratic). -/
lemma pass :
    (∑ k, pair v (mix p.w (coarse P s k)) (mix q.w (coarse Q t k))) =
      prob p q v P Q fun _ _ u b => if s u = t b then 1 else 0 := by
  have e (S : I → Op ι) (T : J → Op κ) : pair v (mix p.w S) (mix q.w T) =
      p.E fun i => q.E fun j => pair v (S i) (T j) := by
    rw [pair_mix_l]
    simp only [Draw.E,pair_mix_r]
  simp_rw [e]
  simp only [prob,coarse,ite_mul,one_mul,zero_mul]
  simp only [← Draw.sum,group_match]

variable [Fintype A] [DecidableEq A] (f : O → U → A)

/-- Refine the same summary by the fresh answer (eq:quadratic). -/
def part (k : K) (a : O) (i : I) (b : A) :=
  group (P i).E (fun u => (s u,f a u)) (k,b)

omit [Fintype I] [Fintype K] in
omit [Fintype A] in
/-- Each refined answer effect is positive (eq:quadratic). -/
lemma part_pos (k : K) (a : O) (i : I) (b : A) : 0 ≤ part P s f k a i b :=
  group_pos (fun u => ((P i).posSemidef u).nonneg) _ _

omit [Fintype I] [Fintype K] in
/-- Summing the refined answers recovers their tag effect (eq:quadratic). -/
lemma part_total (k : K) (a : O) (i : I) : (∑ b, part P s f k a i b) = coarse P s k i :=
  group_refine _ _ (f a) _

#print axioms pass
#print axioms part_total
end MIPStar.GapFormal.Power
