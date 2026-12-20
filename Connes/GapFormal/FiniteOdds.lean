import Connes.GapFormal.MenuMass

/-! Dinur/paper/costscaleprice.tex. The 38-bit batch tag and fair
orientation permit rational weights. Clear one common denominator only
after forgetting all sampling witnesses. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]

/-- A nonnegative rational weight represented by natural tickets (sec:scaleprice). -/
def Odds (x : ℝ) : Prop := ∃ a b : ℕ, 0 < b ∧ x = a/(b:ℝ)

namespace Odds
variable {x y : ℝ}

/-- Zero is an admissible rational weight (sec:scaleprice). -/
lemma zero : Odds 0 := ⟨0,1,by decide,by norm_num⟩
/-- One is an admissible rational weight (sec:scaleprice). -/
lemma one : Odds 1 := ⟨1,1,by decide,by norm_num⟩

/-- Rational weights are closed under addition (sec:scaleprice). -/
lemma add (h : Odds x) (e : Odds y) : Odds (x+y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := e
  refine ⟨a*d+c*b,b*d,by positivity,?_⟩
  push_cast
  field_simp

/-- Rational weights are closed under multiplication (sec:scaleprice). -/
lemma mul (h : Odds x) (e : Odds y) : Odds (x*y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := e
  exact ⟨a*c,b*d,by positivity,by rw [div_mul_div_comm,Nat.cast_mul,Nat.cast_mul]⟩

/-- Halving a rational weight preserves rationality (sec:scaleprice). -/
lemma half (h : Odds x) : Odds (x/2) := by
  rw [div_eq_mul_inv]
  exact h.mul ⟨1,2,by decide,by norm_num⟩

/-- Finite sums of rational weights remain rational (sec:scaleprice). -/
lemma sum {f : X → ℝ} (h : ∀ i, Odds (f i)) : Odds (∑ i, f i) := by
  classical
  generalize (univ : Finset X) = s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

/-- A finite family of rational weights has one positive common scale (sec:scaleprice). -/
theorem clear {f : X → ℝ} (h : ∀ i, Odds (f i)) :
    ∃ (s : ℝ) (n : X → ℕ), s ≠ 0 ∧ ∀ i, f i = s*n i := by
  classical
  unfold Odds at h
  choose a b hb e using h
  let m := ∏ i, b i
  have hm : 0 < m := prod_pos fun i _ => hb i
  refine ⟨(m:ℝ)⁻¹,fun i => a i * ∏ j ∈ univ.erase i, b j,by positivity,?_⟩
  intro i
  have he : (b i:ℝ) * (∏ j ∈ univ.erase i, b j : ℕ) = m := by
    exact_mod_cast mul_prod_erase univ b (mem_univ i)
  have hb0 := hb i
  rw [e,Nat.cast_mul,inv_mul_eq_div,div_eq_div_iff (by positivity) (by positivity)]
  rw [← he]
  ring

end Odds

/-- Every finite draw in the sampler is built with rational weights (sec:scaleprice). -/
def FiniteOdds (p : Draw X) := ∀ x, Odds (p.w x)

namespace FiniteOdds
variable {Y : Type} [Fintype Y] {p : Draw X}

/-- The uniform finite draw has rational weights (sec:scaleprice). -/
theorem uniform (X : Type) [Fintype X] [Nonempty X] : FiniteOdds (Draw.uniform X) :=
  fun _ => ⟨1,Fintype.card X,Fintype.card_pos,by simp [Draw.uniform]⟩

/-- Mapping a rational draw preserves rationality (sec:scaleprice). -/
theorem map (h : FiniteOdds p) (f : X → Y) : FiniteOdds (p.map f) := by
  intro y
  simp only [Draw.map,push]
  apply Odds.sum
  intro x
  dsimp only
  split <;> [exact h x; exact Odds.zero]

/-- Sampling in two rational stages gives rational final weights (sec:scaleprice). -/
theorem bind (h : FiniteOdds p) {f : X → Draw Y} (e : ∀ x, FiniteOdds (f x)) :
    FiniteOdds (p.bind f) := fun y => Odds.sum fun x => (h x).mul (e x y)

/-- Independent rational draws have rational joint weights (sec:scaleprice). -/
theorem product (h : FiniteOdds p) {q : Draw Y} (e : FiniteOdds q) :
    FiniteOdds (p.product q) := h.bind fun _ => e.map _

/-- Fair orientation preserves rationality (sec:scaleprice). -/
theorem oriented {r : Draw (X × X)} (h : FiniteOdds r) : FiniteOdds (fair r) :=
  fun z => ((h z).add (h z.swap)).half

#print axioms map
#print axioms bind
end FiniteOdds
#print axioms Odds.clear
end MIPStar.GapFormal.ScalePrice
