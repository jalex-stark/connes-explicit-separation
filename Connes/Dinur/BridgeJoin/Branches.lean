import Connes.Dinur.BridgeJoin.Stack
import Connes.Dinur.BridgeJoin.Realize

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Unnormalised superposition with a shared classical branch label. -/

structure Law (F : Type) [Fintype F] where
  w : F → ℝ
  pos : ∀ f, 0 ≤ w f
  total : ∑ f, w f = 1

abbrev Branch (F K L R : Type) := F × K × L × R

variable {F K L R ι κ : Type} [Fintype F] [Fintype K] [Fintype L] [Fintype R]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (μ : Law F) (p : F → L → ℝ) (q : F → R → ℝ)

def weight (c : Branch F K L R) : ℝ :=
  μ.w c.1 * (p c.1 c.2.2.1 * q c.1 c.2.2.2)

omit [Fintype L] [Fintype R] [Fintype K] in
theorem weight_nn (hp : ∀ f l, 0 ≤ p f l) (hq : ∀ f r, 0 ≤ q f r)
    (c : Branch F K L R) : 0 ≤ weight μ p q c :=
  mul_nonneg (μ.pos _) (mul_nonneg (hp _ _) (hq _ _))

theorem weighted (z : F → K → L → R → ℝ) :
    (∑ c : Branch F K L R, weight μ p q c * z c.1 c.2.1 c.2.2.1 c.2.2.2) =
    ∑ f, μ.w f * ∑ k, ∑ l, p f l * ∑ r, q f r * z f k l r := by
  simp only [Fintype.sum_prod_type, weight, Finset.mul_sum, mul_assoc]

section
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable [DecidableEq F] [DecidableEq K] [DecidableEq L] [DecidableEq R]

def bundle (v : ι × κ → ℂ) (D : F → K → L → Matrix U ι ℂ) (E : F → K → R → Matrix V κ ℂ) :=
  stack (weight μ p q) fun c : Branch F K L R =>
    (D c.1 c.2.1 c.2.2.1 ⊗ₖ E c.1 c.2.1 c.2.2.2) *ᵥ v

omit [DecidableEq ι] [DecidableEq κ] in
theorem bundle_change_l (v : ι × κ → ℂ) (D D' : F → K → L → Matrix U ι ℂ)
    (E : F → K → R → Matrix V κ ℂ) :
    bundle μ p q v D E - bundle μ p q v D' E =
      bundle μ p q v (fun f k l => D f k l - D' f k l) E := by
  simp only [bundle, stack_sub, tensor_sub_l, Matrix.sub_mulVec]

omit [DecidableEq ι] [DecidableEq κ] in
theorem bundle_change_r (v : ι × κ → ℂ) (D : F → K → L → Matrix U ι ℂ)
    (E E' : F → K → R → Matrix V κ ℂ) :
    bundle μ p q v D E - bundle μ p q v D E' =
      bundle μ p q v D (fun f k r => E f k r - E' f k r) := by
  simp only [bundle, stack_sub, tensor_sub_r, Matrix.sub_mulVec]

omit [DecidableEq ι] [DecidableEq κ] in
theorem bundle_sq (hp : ∀ f l, 0 ≤ p f l) (hq : ∀ f r, 0 ≤ q f r) (v : ι × κ → ℂ)
    (D : F → K → L → Matrix U ι ℂ) (E : F → K → R → Matrix V κ ℂ) :
    sq (bundle μ p q v D E) =
    ∑ f, μ.w f * ∑ k, pair v (mix (p f) fun l => gram (D f k l))
      (mix (q f) fun r => gram (E f k r)) := by
  rw [bundle, stack_sq _ (weight_nn μ p q hp hq)]
  simp only [sq_factor, pair_mix_l]
  simp only [pair_mix_r]
  exact weighted μ p q (fun f k l r => pair v (gram (D f k l)) (gram (E f k r)))

omit [DecidableEq ι] [DecidableEq κ] in
theorem bundle_eval (hp : ∀ f l, 0 ≤ p f l) (hq : ∀ f r, 0 ≤ q f r) (v : ι × κ → ℂ)
    (D : F → K → L → Matrix U ι ℂ) (E : F → K → R → Matrix V κ ℂ)
    (M : Branch F K L R → Op U) (N : Branch F K L R → Op V) :
    pair (bundle μ p q v D E) (blockDiagonal M) (blockDiagonal N) =
      ∑ f, μ.w f * ∑ k, ∑ l, p f l * ∑ r, q f r *
        pair v ((D f k l)ᴴ * M (f,k,l,r) * D f k l) ((E f k r)ᴴ * N (f,k,l,r) * E f k r) := by
  rw [bundle, stack_pair _ (weight_nn μ p q hp hq)]
  simp only [pair_factor]
  exact weighted μ p q (fun f k l r =>
    pair v ((D f k l)ᴴ * M (f,k,l,r) * D f k l) ((E f k r)ᴴ * N (f,k,l,r) * E f k r))

end

variable {X Y A B I J : Type} [Fintype A] [Fintype B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (S : Side F K L R X A I ι) (T : Side F K R L Y B J κ)
variable (v : ι × κ → ℂ)

def pass : ℝ := ∑ f, μ.w f * ∑ k, pair v (S.mean f k) (T.mean f k)

def answer (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  ∑ f, μ.w f * ∑ k, ∑ l, S.seed f l * ∑ r, T.seed f r *
    pair v (S.part f k x l r a) (T.part f k y r l b)

theorem answer_index (x : X) (y : Y) (a : A) (b : B) :
    answer μ S T v x y a b =
     ∑ f, μ.w f * ∑ k, ∑ l, S.seed f l * ∑ r, T.seed f r *
       ∑ i, S.hit f x l i * ∑ j, T.hit f y r j *
         pair v (S.e f k l r x a i) (T.e f k r l y b j) := by
  simp only [answer, Side.part, pair_mix_l]
  simp only [pair_mix_r]

#print axioms bundle_sq
#print axioms bundle_eval
#print axioms answer_index

end MIPStar.Connes.Dinur.BridgeJoin
