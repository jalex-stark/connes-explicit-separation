import Connes.GapFormal.QuadTags

/-! costpower.tex eq:quadratic. Count every failed outside position on accepted flags. -/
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
  {p : Draw I} {q : Draw J} (v : ι × κ → ℂ) (P : I → POVM U ι) (Q : J → POVM V κ)
  (s : U → K) (t : V → K)

variable [Fintype O] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (f : O → U → A) (l : O → V → B) {G : Game X Y A B}
  {z : O → I → X} {w : O → J → Y}


/-- Count of failures, used only on the pass event (eq:quadratic). -/
def failures (G : Game X Y A B) (z : O → I → X) (w : O → J → Y)
    (f : O → U → A) (l : O → V → B) (i : I) (j : J) (u : U) (b : V) :=
  ∑ a, if G.V (z a i) (w a j) (f a u) (l a b) then (0:ℝ) else 1

/-- Sum the conditional failure charges over exposed tags and uninspected positions
(eq:quadratic). -/
lemma sum_bad :
    (∑ k, ∑ a, bad G p q z w v (part P s f k) (part Q t l k) a) =
    prob p q v P Q (fun i j u b => if s u = t b then failures G z w f l i j u b else 0) := by
  rw [sum_comm]
  simp only [bad,← Draw.sum,part,reject_group,prob]
  refine p.cong fun i => q.cong fun j => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases e : s u = t b
  · simp only [if_pos e,failures,Finset.sum_mul,ite_mul,zero_mul,one_mul]
  · simp [e]

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
  [DecidableEq X] [DecidableEq Y] {δ r : ℝ}

/-- The conditional flag bound, in terms of the original joint answer distribution
(eq:quadratic). -/
theorem flags (g : Free G) (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (hv : BridgeJoin.sq v = 1)
    (h : Letters p z) (k : Letters q w) :
    let b := prob p q v P Q (fun _ _ u b => if s u = t b then 1 else 0)
    let d := prob p q v P Q (fun i j u b => if s u = t b then failures G z w f l i j u b else 0)
    Fintype.card O * (r*(1-r)*δ) * b - (1-r)*d ≤ 2*r*(1-b) := by
  have e := sum_le_sum (s := univ) fun a _ =>
    positions v g ht hq hd hr hu h k (pos P s a) (pos Q t a) (below P s a) (below Q t a)
      (part_pos P s f a) (part_pos Q t l a) (part_total P s f a) (part_total Q t l a)
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,
    sum_sub_distrib,sum_sub_distrib,← pair_sum_r,← pair_sum_l,mean_total,mean_total,pair_one,
    hv,pass,sum_bad] at e
  exact e.trans_eq (by ring)

#print axioms sum_bad
#print axioms flags
end MIPStar.GapFormal.Power
