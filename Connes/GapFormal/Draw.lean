import Connes.GapFormal.Laws
import Connes.Dinur.BridgeJoin.Branches

/-! Dinur/paper/costprices.tex. Finite sampling with repetitions.
Keep one probability for each *visible* pair, summing over its witnesses. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Connes.Dinur Finset
set_option maxHeartbeats 900000

/-- Normalized finite weights for the trial sampler (sec:prices). -/
structure Draw (X : Type) [Fintype X] extends BridgeJoin.Law X

namespace Draw
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (p : Draw X)

/-- Expectation of a real observable under the finite draw (sec:prices). -/
def E (f : X → ℝ) := ∑ x, p.w x * f x

/-- A constant has its own value as expectation (sec:prices). -/
lemma const (r : ℝ) : p.E (fun _ => r) = r := by rw [E,← sum_mul,p.total,one_mul]

/-- Expectation of the sum of two observables (sec:prices). -/
lemma add (f g : X → ℝ) :
    p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp only [E,mul_add,sum_add_distrib]

/-- Expectation of the difference of two observables (sec:prices). -/
lemma sub (f g : X → ℝ) :
    p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

/-- Pull a left scalar out of the expectation (sec:prices). -/
lemma scale (r : ℝ) (f : X → ℝ) : p.E (fun x => r*f x) = r*p.E f := by
  simp only [E,Finset.mul_sum,mul_left_comm r]

/-- Pull a right scalar out of the expectation (sec:prices). -/
lemma scale' (r : ℝ) (f : X → ℝ) : p.E (fun x => f x*r) = p.E f*r := by
  simp only [E,Finset.sum_mul,mul_assoc]

/-- Exchange expectation with a finite sum of observables (sec:prices). -/
lemma sum (f : X → Y → ℝ) : p.E (fun x => ∑ y, f x y) = ∑ y, p.E (fun x => f x y) := by
  simp only [E,Finset.mul_sum]
  rw [sum_comm]

/-- Expectation preserves pointwise order (sec:prices). -/
lemma mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : p.E f ≤ p.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.pos _)

/-- Nonnegative observables have nonnegative expectation (sec:prices). -/
lemma nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  sum_nonneg fun _ _ => mul_nonneg (p.pos _) (h _)

/-- Pointwise equal observables have equal expectations (sec:prices). -/
lemma cong {f g : X → ℝ} (h : ∀ x, f x = g x) : p.E f = p.E g := congrArg _ (funext h)

/-- Exchange the order of two independent draws (sec:prices). -/
lemma flip (q : Draw Y) (f : X → Y → ℝ) :
    p.E (fun x => q.E (f x)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E,Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

/-- Equality of all real expectations determines a finite draw (sec:prices). -/
@[ext] theorem ext {p q : Draw X} (h : ∀ f, p.E f = q.E f) : p = q := by
  classical
  have hw : p.w = q.w := by
    funext x
    simpa [E] using h (fun y => if y = x then 1 else 0)
  rcases p with ⟨⟨_,_,_⟩⟩
  rcases q with ⟨⟨_,_,_⟩⟩
  congr

/-- A deterministic reindexing, which can forget the sampling witness (sec:prices). -/
def map (f : X → Y) : Draw Y where
  w := push p.w f
  pos := push_pos p.pos f
  total := by simpa only [mul_one,p.total] using push_expect p.w f (fun _ => 1)

/-- Evaluate a pushed draw by composing with its map (sec:prices). -/
lemma map_E (f : X → Y) (g : Y → ℝ) :
    (p.map f).E g = p.E (fun x => g (f x)) := push_expect ..

/-- An arbitrary finite conditional sampler (sec:prices). -/
def bind (q : X → Draw Y) : Draw Y where
  w y := p.E (fun x => (q x).w y)
  pos y := p.nn fun x => (q x).pos y
  total := by rw [← p.sum (fun x y => (q x).w y)]; simp only [BridgeJoin.Law.total,p.const]

/-- Evaluate a dependent second draw by iterated expectation (sec:prices). -/
lemma bind_E (q : X → Draw Y) (g : Y → ℝ) :
    (p.bind q).E g = p.E (fun x => (q x).E g) := by
  change (∑ y, p.E (fun x => (q x).w y) * g y) = _
  simp only [← scale']
  exact (p.sum (fun x y => (q x).w y * g y)).symm

/-- Joint law of two independent draws (sec:prices). -/
def product (q : Draw Y) : Draw (X × Y) := p.bind fun x => q.map (x,·)

/-- Evaluate the product draw by nested expectations (sec:prices). -/
lemma product_E (q : Draw Y) (f : X × Y → ℝ) :
    (p.product q).E f = p.E (fun x => q.E (fun y => f (x,y))) := by
  simp only [product,bind_E,map_E]

/-- Uniform draw on a nonempty finite type (sec:prices). -/
def uniform (X : Type) [Fintype X] [Nonempty X] : Draw X where
  w _ := (Fintype.card X : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [nsmul_eq_mul,Fintype.card_ne_zero]

/-- The draw supported at a single point (sec:prices). -/
def point (x : X) : Draw X := by
  classical
  exact { w := fun y => if x = y then 1 else 0
          pos := fun y => by split <;> norm_num
          total := by simp }

/-- Expectation under a point mass evaluates the observable there (sec:prices). -/
lemma point_E (x : X) (f : X → ℝ) : (point x).E f = f x := by
  classical
  simp [point,E]

#print axioms ext
#print axioms bind_E
#print axioms product_E
end Draw
end MIPStar.GapFormal.Signal
