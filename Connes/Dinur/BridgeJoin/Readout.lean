import Connes.Dinur.BridgeJoin.Transfer

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Build the summary submeasurements by coarse-graining a single full
measurement at each index. The answer at the fresh seed is read from that
same outcome. Repeated positions therefore require no independence. -/

structure Local (I O ι : Type) [Fintype O] [DecidableEq ι] where
  E : I → O → Op ι
  pos : ∀ i o, 0 ≤ E i o
  total : ∀ i, ∑ o, E i o = 1

structure Readout (F K L R X A I O : Type) where
  tag : F → I → O → K
  get : F → L → R → X → I → O → A

variable {K O P A B ι κ : Type} [Fintype K] [DecidableEq K] [Fintype O] [Fintype P]

def group (E : O → Op ι) (t : O → K) (k : K) :=
  ∑ o, if t o = k then E o else 0

theorem group_sum (E : O → Op ι) (t : O → K) : ∑ k, group E t k = ∑ o, E o := by
  unfold group
  rw [sum_comm]
  simp

omit [Fintype K] in
theorem group_pos {E : O → Op ι} (h : ∀ o, 0 ≤ E o) (t : O → K) (k : K) :
    0 ≤ group E t k := by
  refine sum_nonneg fun o _ => ?_
  split
  · exact h o
  · exact le_rfl

omit [Fintype K] in
theorem group_refine [Fintype A] [DecidableEq A] (E : O → Op ι) (t : O → K)
    (s : O → A) (k : K) :
    (∑ a, group E (fun o => (t o, s o)) (k,a)) = group E t k := by
  unfold group
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  by_cases h : t o = k <;> simp [h]

variable [Fintype ι] [Fintype κ]

omit [Fintype K] in
theorem group_pair {J : Type} [DecidableEq J] (v : ι × κ → ℂ) (E : O → Op ι) (G : P → Op κ)
    (t : O → K) (s : P → J) (k : K) (j : J) :
    pair v (group E t k) (group G s j) =
    ∑ o, ∑ p, if t o = k ∧ s p = j then pair v (E o) (G p) else 0 := by
  unfold group
  rw [pair_sum_l]
  refine sum_congr rfl fun o _ => ?_
  rw [pair_sum_r]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : t o = k <;> by_cases g : s p = j <;> simp [h,g,pair]

theorem group_match (v : ι × κ → ℂ) (E : O → Op ι) (G : P → Op κ)
    (t : O → K) (s : P → K) :
    (∑ k, pair v (group E t k) (group G s k)) =
    ∑ o, ∑ p, if t o = s p then pair v (E o) (G p) else 0 := by
  simp only [group_pair]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp [ite_and, eq_comm]

theorem group_answers [DecidableEq A] [DecidableEq B]
    (v : ι × κ → ℂ) (E : O → Op ι) (G : P → Op κ)
    (t : O → K) (s : P → K) (f : O → A) (g : P → B) (a : A) (b : B) :
    (∑ k, pair v (group E (fun o => (t o, f o)) (k,a))
      (group G (fun p => (s p, g p)) (k,b))) =
    ∑ o, ∑ p, if t o = s p ∧ f o = a ∧ g p = b then pair v (E o) (G p) else 0 := by
  simp only [group_pair]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases ha : f o = a <;> by_cases hb : g p = b <;> simp [ha,hb,ite_and]
  simp [eq_comm]

variable {F L R X I : Type} [Fintype L] [Fintype I] [DecidableEq I] [DecidableEq ι]
  [Fintype A] [DecidableEq A]

def grouped (H : Scheme F L X I) (r : Readout F K L R X A I O)
    (D : Local I O ι) : Side F K L R X A I ι where
  toScheme := H
  E f k i := group (D.E i) (r.tag f i) k
  pos _ _ i := group_pos (D.pos i) _ _
  sub _ i := (group_sum _ _).trans (D.total i) |>.le
  e f k l u x a i := group (D.E i) (fun o => (r.tag f i o, r.get f l u x i o)) (k,a)
  epos _ _ _ _ _ _ i := group_pos (D.pos i) _ _
  fine f k l u x i := group_refine _ (r.tag f i) (r.get f l u x i) k

#print axioms grouped
#print axioms group_match
#print axioms group_answers
end MIPStar.Connes.Dinur.BridgeJoin
