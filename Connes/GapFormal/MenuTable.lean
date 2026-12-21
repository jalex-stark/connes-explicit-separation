import Connes.GapFormal.SecantWidths
import Connes.GapFormal.FormatLaw

/-! Dinur/paper/costscaleprice.tex. The 38-bit batch tag and fair
orientation permit rational weights. Clear one common denominator only
after forgetting all sampling witnesses (sec:scaleprice). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]

section

/-- A nonnegative rational weight represented by natural tickets. -/
def Odds (x : ℝ) : Prop := ∃ a b : ℕ, 0 < b ∧ x = a/(b:ℝ)

namespace Odds
variable {x y : ℝ}

/-- Zero is an admissible rational weight. -/
lemma zero : Odds 0 := ⟨0,1,by decide,by norm_num⟩
/-- One is an admissible rational weight. -/
lemma one : Odds 1 := ⟨1,1,by decide,by norm_num⟩

/-- Rational weights are closed under addition. -/
lemma add (h : Odds x) (e : Odds y) : Odds (x+y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := e
  refine ⟨a*d+c*b,b*d,by positivity,?_⟩
  push_cast
  field_simp

/-- Rational weights are closed under multiplication. -/
lemma mul (h : Odds x) (e : Odds y) : Odds (x*y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := e
  exact ⟨a*c,b*d,by positivity,by rw [div_mul_div_comm,Nat.cast_mul,Nat.cast_mul]⟩

/-- Halving a rational weight preserves rationality. -/
lemma half (h : Odds x) : Odds (x/2) := by
  rw [div_eq_mul_inv]
  exact h.mul ⟨1,2,by decide,by norm_num⟩

/-- Finite sums of rational weights remain rational. -/
lemma sum {f : X → ℝ} (h : ∀ i, Odds (f i)) : Odds (∑ i, f i) := by
  classical
  generalize (univ : Finset X) = s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

/-- A finite family of rational weights has one positive common scale. -/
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

/-- Every finite draw in the sampler is built with rational weights. -/
def FiniteOdds (p : Draw X) := ∀ x, Odds (p.w x)

namespace FiniteOdds
variable {Y : Type} [Fintype Y] {p : Draw X}

/-- The uniform finite draw has rational weights. -/
theorem uniform (X : Type) [Fintype X] [Nonempty X] : FiniteOdds (Draw.uniform X) :=
  fun _ => ⟨1,Fintype.card X,Fintype.card_pos,by simp [Draw.uniform]⟩

/-- Mapping a rational draw preserves rationality. -/
theorem map (h : FiniteOdds p) (f : X → Y) : FiniteOdds (p.map f) := by
  intro y
  simp only [Draw.map,push]
  apply Odds.sum
  intro x
  dsimp only
  split <;> [exact h x; exact Odds.zero]

/-- Sampling in two rational stages gives rational final weights. -/
theorem bind (h : FiniteOdds p) {f : X → Draw Y} (e : ∀ x, FiniteOdds (f x)) :
    FiniteOdds (p.bind f) := fun y => Odds.sum fun x => (h x).mul (e x y)

/-- Independent rational draws have rational joint weights. -/
theorem product (h : FiniteOdds p) {q : Draw Y} (e : FiniteOdds q) :
    FiniteOdds (p.product q) := h.bind fun _ => e.map _

/-- Fair orientation preserves rationality. -/
theorem oriented {r : Draw (X × X)} (h : FiniteOdds r) : FiniteOdds (fair r) :=
  fun z => ((h z).add (h z.swap)).half

end FiniteOdds

end

/-! Dinur/paper/costdirect.tex and costscaleprice.tex. Structural slot
laws from rational finite sampling of the six comparisons (sec:direct). -/
namespace Menu

variable (m : Menu X)

/-- Rationality can be checked independently on each draw. -/
structure Rational : Prop where
  side : ∀ s, FiniteOdds (m.side s)
  p : FiniteOdds m.P
  j : FiniteOdds m.J
  i : FiniteOdds m.I
  a : FiniteOdds m.A
  c : FiniteOdds m.C
  b : FiniteOdds m.B

/-- Check the required weights of the independent style distribution. -/
private lemma nu_odds (s : Style) : Odds (W.ν s) := by
  cases s
  · exact ⟨1756938028062905368330172,2726946369251416792195673,by decide,
      by norm_num [W.ν,W.L,W.ind,W.both,W.F,W.u]⟩
  · exact ⟨431194265502415232271166,2726946369251416792195673,by decide,
      by norm_num [W.ν,W.R,W.ind,W.both,W.F,W.u]⟩
  · exact ⟨502135,2541313,by decide,by norm_num [W.ν,W.ind,W.both,W.F]⟩
  · exact Odds.zero

/-- Check the sampling weights for all six tests and the independent branch. -/
private lemma odds_ledger : Odds W.P ∧ Odds W.J ∧ Odds W.I ∧ Odds W.A ∧
    Odds W.C ∧ Odds W.B ∧ Odds W.ind := by
  exact ⟨⟨55823739,100000000,by decide,by norm_num [W.P]⟩,
    ⟨24858731,100000000,by decide,by norm_num [W.J]⟩,
    ⟨2838088,100000000,by decide,by norm_num [W.I]⟩,
    ⟨2173013,100000000,by decide,by norm_num [W.A]⟩,
    ⟨10630397,100000000,by decide,by norm_num [W.C]⟩,
    ⟨1134719,100000000,by decide,by norm_num [W.B]⟩,
    ⟨2541313,100000000,by decide,by norm_num [W.ind,W.both,W.F]⟩⟩

variable {m} {V : X → X → D → D → Bool}

/-- The independent marginal on line, batch and full prompts has rational weights. -/
lemma Rational.nu (h : m.Rational) : FiniteOdds m.ν :=
  fun x => (((nu_odds .line).mul (h.side _ x)).add
    ((nu_odds .batch).mul (h.side _ x))).add ((nu_odds .full).mul (h.side _ x))

/-- Integer realization for the whole slot after summing all preimages. -/
theorem Rational.discrete (h : m.Rational) (V : X → X → D → D → Bool) :
    Discrete (m.physical V) := by
  obtain ⟨p,j,i,a,c,b,v⟩ := odds_ledger
  have f (z) : Odds (m.raw 1 z) := by
    rw [raw,one_mul]
    exact (((((p.mul (h.p.oriented z)).add (j.mul (h.j.oriented z))).add
      (a.mul (h.a.oriented z))).add (c.mul (h.c.oriented z))).add
      (b.mul (h.b.oriented z))).add ((i.mul (h.i.oriented z)).add
        (v.mul (h.nu.product h.nu z)))
  obtain ⟨s,n,hs,e⟩ := Odds.clear f
  exact ⟨s,fun x y => n (x,y),hs,fun x y => e (x,y)⟩

/-- Rules before the finite-dimensional bound. The codec may read only the fields required by the
visible format. -/
theorem slot [Fintype D] (v : m.Valid) (o : m.Rational) (c : Codec widths X D)
    (f : m.Profile c.kind) (cmp : Comparison (m.physical V)) (mirror : Mirrors V)
    (seen : Visible (m.physical V) c c) : Slot (m.physical V) c c :=
  ⟨by rw [physical,total,W.total]; norm_num,o.discrete V,cmp,mirror,seen,
    (f.both v V).1,(f.both v V).2⟩

end Menu

end MIPStar.GapFormal.ScalePrice
