import Connes.Dinur.BridgeFiber.Variance
import Connes.Dinur.BridgePVM.Refine

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Single-side data at a flag. Summary indices may be absent on one
side, represented by zero effects. The two uniform distributions on
the original fiber and on hits are extended by zero. -/

/-- The covariance ratio varies with the actual rank of the flag.
Its uniform upper bound is the advertised squared cost. -/
structure Scheme (F L X I : Type) [Fintype L] [Fintype I] [DecidableEq I] where
  ratio : F → X → ℝ
  coeff : X → ℝ
  seed : F → L → ℝ
  base : F → I → ℝ
  hit : F → X → L → I → ℝ
  design : ∀ f x, Design (seed f) (base f) (hit f x) (ratio f x)
  bound : ∀ f x, ratio f x ≤ coeff x

/-- F indexes flags, K matched summaries, L and R the two seeds.
A local answer may depend on both seeds. The restricted fiber depends
only on the local seed and letter. -/
structure Side (F K L R X A I ι : Type)
    [Fintype K] [Fintype L] [Fintype A] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    extends Scheme F L X I where
  E : F → K → I → Op ι
  pos : ∀ f k i, 0 ≤ E f k i
  sub : ∀ f i, (∑ k, E f k i) ≤ 1
  e : F → K → L → R → X → A → I → Op ι
  epos : ∀ f k l r x a i, 0 ≤ e f k l r x a i
  fine : ∀ f k l r x i, (∑ a, e f k l r x a i) = E f k i

variable {F K L R X A I ι : Type} [Fintype F] [Fintype K] [Fintype L] [Fintype R]
  [Fintype X] [Nonempty X] [Fintype A] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]

section
variable {p : L → ℝ} {w : I → ℝ} {m : L → I → ℝ} {a : ℝ}

omit [DecidableEq I] in
theorem mix_nn (hw : ∀ i, 0 ≤ w i) (C : I → Op ι) (hC : ∀ i, 0 ≤ C i) :
    0 ≤ mix w C := by
  exact sum_nonneg fun i _ => smul_nonneg (hw i) (hC i)

omit [DecidableEq I] in
theorem mix_le (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (C : I → Op ι)
    (hC : ∀ i, C i ≤ 1) : mix w C ≤ 1 := by
  calc
    _ ≤ ∑ i, w i • (1 : Op ι) :=
      sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (hC i) (hw i)
    _ = 1 := by rw [← Finset.sum_smul, mass, one_smul]

omit [DecidableEq I] [Fintype ι] [DecidableEq ι] in
theorem mix_sum (w : I → ℝ) (C : K → I → Op ι) :
    (∑ k, mix w (C k)) = mix w (fun i => ∑ k, C k i) := by
  simp only [mix, Finset.smul_sum]
  exact sum_comm

omit [Fintype ι] [DecidableEq ι] in
theorem mix_design (h : Design p w m a) (C : I → Op ι) :
    mix p (fun o => mix (m o) C) = mix w C := by
  simp only [mix, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul, h.first]

end

namespace Side
variable (S : Side F K L R X A I ι)

def mean (f : F) (k : K) := mix (S.base f) (S.E f k)
def cond (f : F) (k : K) (x : X) (l : L) := mix (S.hit f x l) (S.E f k)
def part (f : F) (k : K) (x : X) (l : L) (r : R) (a : A) :=
  mix (S.hit f x l) (S.e f k l r x a)

omit [Fintype F] [Fintype R] [Fintype X] in
theorem mean_nn (f : F) (k : K) : 0 ≤ S.mean f k :=
  mix_nn (S.design f (Classical.arbitrary X)).base _ (S.pos f k)

omit [Fintype F] [Fintype R] [Fintype X] in
theorem mean_sum (f : F) : ∑ k, S.mean f k ≤ 1 := by
  unfold mean
  rw [mix_sum]
  have h := S.design f (Classical.arbitrary X)
  exact mix_le h.base h.base_total _ (S.sub f)

omit [Fintype F] [Fintype R] [Fintype X] [Nonempty X] in
theorem below (f : F) (k : K) (i : I) : S.E f k i ≤ 1 :=
  (single_le_sum (f := fun k => S.E f k i) (fun j _ => S.pos f j i) (mem_univ k)).trans (S.sub f i)

omit [Fintype F] [Fintype R] [Fintype X] [Nonempty X] in
theorem cond_nn (f : F) (k : K) (x : X) (l : L) : 0 ≤ S.cond f k x l :=
  mix_nn ((S.design f x).cond l) _ (S.pos f k)

omit [Fintype F] [Fintype R] [Fintype X] [Nonempty X] in
theorem cond_mean (f : F) (k : K) (x : X) :
    mix (S.seed f) (S.cond f k x) = S.mean f k :=
  mix_design (S.design f x) _

omit [Fintype F] [Fintype R] [Fintype X] [Nonempty X] in
theorem part_nn (f : F) (k : K) (x : X) (l : L) (r : R) (a : A) : 0 ≤ S.part f k x l r a :=
  mix_nn ((S.design f x).cond l) _ (S.epos f k l r x a)

omit [Fintype F] [Fintype R] [Fintype X] [Nonempty X] in
theorem part_sum (f : F) (k : K) (x : X) (l : L) (r : R) :
    (∑ a, S.part f k x l r a) = S.cond f k x l := by
  unfold part
  rw [mix_sum]
  simp only [S.fine, cond]

omit [Fintype F] [Fintype R] [Fintype X] [Nonempty X] in
theorem covariance (f : F) (k : K) (x : X) :
    (∑ l, S.seed f l • ((S.cond f k x l - S.mean f k) * (S.cond f k x l - S.mean f k))) ≤
      S.coeff x • (S.mean f k - S.mean f k * S.mean f k) :=
  by
    refine (BridgeFiber.variance (S.design f x) (S.E f k) (S.pos f k) (S.below f k)).trans ?_
    have h := S.design f x
    refine smul_le_smul_of_nonneg_right (S.bound f x) (sub_nonneg.mpr (BridgeFiber.effect_sq_le ?_ ?_))
    · exact mix_nn h.base _ (S.pos f k)
    · exact mix_le h.base h.base_total _ (S.below f k)

abbrev Keys (F K X L : Type) := (F × K) ⊕ (F × K × X × L)

def effects : Keys F K X L → Op ι
  | .inl (f,k) => S.mean f k
  | .inr (f,k,x,l) => S.cond f k x l

omit [Fintype F] [Fintype R] [Fintype X] in
theorem effects_nn : ∀ t, 0 ≤ S.effects t
  | .inl (f,k) => S.mean_nn f k
  | .inr (f,k,x,l) => S.cond_nn f k x l

omit [Fintype F] [Fintype R] [Fintype X] in
theorem effects_le : ∀ t, S.effects t ≤ 1
  | .inl (f,k) => by
    have h := S.design f (Classical.arbitrary X)
    exact mix_le h.base h.base_total _ (S.below f k)
  | .inr (f,k,x,l) =>
    mix_le ((S.design f x).cond l) ((S.design f x).cond_total l) _ (S.below f k)

end Side

#print axioms Side.covariance
#print axioms Side.cond_mean
#print axioms Side.part_sum
end MIPStar.Connes.Dinur.BridgeJoin
