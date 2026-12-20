import Connes.GapFormal.QuadBranch

/-! costpower.tex, eq:quadratic. Sum one branch over every uninspected position. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {O I J X Y A B ι κ : Type}
  [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  {p : Draw I} {q : Draw J} {z : O → I → X} {w : O → J → Y}
  {G : Game X Y A B}
local notation "UX" => Draw.uniform X
local notation "UY" => Draw.uniform Y
variable [Fintype O] [DecidableEq X] [DecidableEq Y] [DecidableEq ι] [DecidableEq κ]
  {h : Letters p z} {k : Letters q w} {S : I → Op ι} {T : J → Op κ}
  {e : O → I → A → Op ι} {f : O → J → B → Op κ}
  (L : Letters.Lifted h S e) (R : Letters.Lifted k T f) (v : ι × κ → ℂ)
  {δ r : ℝ}


/-- Counting rather than probability measure on positions leaves the two charges independent of
the number of sites (eq:quadratic). -/
theorem positions [Nonempty A] [Nonempty B] (g : Free G) (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1-δ) (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1)
    (h : Letters p z) (k : Letters q w)
    (s : ∀ i, 0 ≤ S i) (t : ∀ j, 0 ≤ T j)
    (s' : ∀ i, S i ≤ 1) (t' : ∀ j, T j ≤ 1)
    (ep : ∀ a i b, 0 ≤ e a i b) (fp : ∀ a j c, 0 ≤ f a j c)
    (et : ∀ a i, ∑ b, e a i b = S i) (ft : ∀ a j, ∑ c, f a j c = T j) :
    Fintype.card O * (r*(1-r)*δ) * pair v (mix p.w S) (mix q.w T) -
      (1-r)*(∑ a, bad G p q z w v e f a) ≤
    r*((pair v 1 (mix q.w T) - pair v (mix p.w S) (mix q.w T)) +
      (pair v (mix p.w S) 1 - pair v (mix p.w S) (mix q.w T))) := by
  obtain ⟨l⟩ := h.lift S e s s' ep et
  obtain ⟨m⟩ := k.lift T f t t' fp ft
  have b := sum_le_sum (s := univ) fun a _ => branch l m v g ht hq hd hr hu a
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    ← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,← pair_sum_l,← pair_sum_r] at b
  refine b.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hr.le)
  · rw [← pair_sub_l]
    exact pair_le_l v l.change (mix_nn q.pos T t)
  · rw [← pair_sub_r]
    exact pair_le_r v (mix_nn p.pos S s) m.change

#print axioms positions
end MIPStar.GapFormal.Power
