module

public import Connes.Binary.Vectors

@[expose] public section
/-! For a nonclassically satisfiable binary game, two paths of implications
give an explicit loss for every commuting strategy on every Hilbert space. -/
namespace MIPStar.Connes.Binary

open Relation
noncomputable section

/-- Number of literals, with a positive floor to cover the empty question sets. -/
def count (X Y : Type*) [Fintype X] [Fintype Y] : ℝ :=
  max 1 (Fintype.card (Literal X Y) : ℝ)

theorem count_one (X Y : Type*) [Fintype X] [Fintype Y] : 1 ≤ count X Y := le_max_left _ _

theorem count_mul (X Y : Type*) [Fintype X] [Fintype Y] : 1 ≤ 8 * count X Y :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (count_one X Y)

variable {X Y : Type*} [Fintype X] [Fintype Y] {G : Game X Y (Fin 2) (Fin 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y (Fin 2) (Fin 2) H) {W : ℝ}

/-- Telescoping along a path. Each source contributes its incident charge just once. -/
theorem route_energy [DecidableEq (Literal X Y)] (w : Budget G W)
    {i j : Literal X Y} {D : Finset (Literal X Y)} (p : Route (Edge G) i j D) :
    (i = j ∧ D = ∅) ∨
    (0 < (D.card : ℝ) ∧ energy S i j ≤
      D.card * (prob S j - prob S i + 2 * W * ∑ z ∈ D, loss G S z)) := by
  induction p with
  | start => exact .inl ⟨rfl,rfl⟩
  | @push j k D p e _ _ ih =>
    right
    rw [Finset.card_insert_of_notMem p.fresh,Nat.cast_add,Nat.cast_one,
      Finset.sum_insert p.fresh]
    refine ⟨by positivity,?_⟩
    rcases ih with ⟨rfl,rfl⟩ | ⟨hd,hl⟩
    · simpa using energy_edge S w e
    · have he := mul_le_mul_of_nonneg_left (energy_edge S w e) hd.le
      have hu : energy S i j + D.card * energy S j k ≤
          D.card * (prob S k - prob S i + 2 * W * (loss G S j + ∑ z ∈ D, loss G S z)) := by
        linarith only [hl,he]
      apply le_of_mul_le_mul_left _ hd
      exact (energy_step S i j k hd.le).trans
        ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (D.card : ℝ) + 1)).trans
          (le_of_eq (by ring)))

/-- Each source set has at most count X Y entries. Summing incident
charges over the two provers counts each loss twice. -/
theorem path_energy (w : Budget G W) {i j : Literal X Y}
    (h : ReflTransGen (Edge G) i j) (hij : i ≠ j) :
    energy S i j ≤ count X Y * (prob S j - prob S i + 4 * W * (1 - G.winProb S.corr)) := by
  classical
  obtain ⟨D,p⟩ := route h
  rcases route_energy S w p with ⟨e,_⟩ | ⟨hd,he⟩
  · exact (hij e).elim
  have hc : (D.card : ℝ) ≤ count X Y := by
    apply le_trans _ (le_max_right _ _)
    exact_mod_cast Finset.card_le_univ D
  have hsum : ∑ z ∈ D, loss G S z ≤ 2 * (1 - G.winProb S.corr) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun z _ _ => loss_nonneg G S z)).trans (loss_total G S)
  have hp := nonneg_of_mul_nonneg_right ((energy_nonneg S i j).trans he) hd
  apply he.trans
  refine mul_le_mul hc ?_ hp (zero_le_one.trans (count_one X Y))
  linarith only [mul_le_mul_of_nonneg_left hsum w.pos.le]

/-- Oppositely directed paths cancel their marginal terms and leave a
positive lower bound on the loss, uniformly over all commuting strategies. -/
theorem cycle_loss (w : Budget G W) (ht : G.total ≠ 0) (hn : ¬ Perfect G) :
    1 ≤ 8 * count X Y * W * (1 - G.winProb S.corr) := by
  obtain ⟨i,h,k⟩ := conflict ht hn
  have hh := path_energy S w h (bar_ne i).symm
  have hk := path_energy S w k (bar_ne i)
  have hl := energy_bar S (bar i)
  rw [bar_bar] at hl
  linarith only [hh,hk,hl,energy_bar S i]

/-- Either a binary game has a perfect deterministic strategy, or its
commuting value has the stated explicit gap from one. The supremum
is bounded directly, without a separate attainment theorem. -/
theorem answer_gap (w : Budget G W) :
    Perfect G ∨ G.coValue ≤ 1 - 1 / (8 * count X Y * W) := by
  by_cases hn : Perfect G
  · exact .inl hn
  right
  have hK := one_le_mul_of_one_le_of_one_le (count_mul X Y) w.one
  by_cases ht : G.total = 0
  · rw [co_zero ht]
    exact margin_nonneg hK
  apply co_margin hK
  intro H _ _ _ S
  exact cycle_loss S w ht hn

#print axioms route_energy
#print axioms path_energy
#print axioms cycle_loss
#print axioms answer_gap

end
end MIPStar.Connes.Binary
