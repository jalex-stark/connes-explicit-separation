import Connes.Dinur.BridgeJoin.Branches

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! The two uses of the matching have opposite orientation. Each one
spends at most one minus the exact mass of the matched summaries. -/
variable {F K L R ι κ : Type} [Fintype F] [Fintype K] [Fintype L] [Fintype R]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (μ : Law F)

theorem charge (u z d : F → K → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ f k, d f k ≤ a * (u f k - z f k)) (hu : ∀ f, ∑ k, u f k ≤ 1) :
    (∑ f, μ.w f * ∑ k, d f k) ≤ a * (1 - ∑ f, μ.w f * ∑ k, z f k) := by
  calc
    _ ≤ ∑ f, μ.w f * (a * (1 - ∑ k, z f k)) := by
      refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (μ.pos _)
      refine (sum_le_sum (s := univ) fun k _ => h f k).trans ?_
      rw [← Finset.mul_sum, sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (hu f) le_rfl) ha
    _ = _ := by
      simp_rw [mul_left_comm (μ.w _) a, ← Finset.mul_sum, mul_sub, mul_one]
      rw [sum_sub_distrib, μ.total, mul_sub, mul_one]

variable {X Y A B I J : Type} [Fintype A] [Fintype B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (S : Side F K L R X A I ι) (T : Side F K R L Y B J κ)
variable [Nonempty X] [Nonempty Y] (v : ι × κ → ℂ)

omit [Fintype F] [Fintype R] in
theorem Side.seed_nn (f : F) (l : L) : 0 ≤ S.seed f l :=
  (S.design f (Classical.arbitrary X)).pos l

omit [Fintype F] [Fintype R] in
theorem Side.seed_total (f : F) : ∑ l, S.seed f l = 1 :=
  (S.design f (Classical.arbitrary X)).total

omit [Fintype F] [Fintype R] in
theorem Side.mix_fixed (f : F) (k : K) :
    mix (S.seed f) (fun _ => S.mean f k) = S.mean f k := by
  rw [mix, ← Finset.sum_smul, S.seed_total, one_smul]

theorem pass_nn : 0 ≤ pass μ S T v :=
  sum_nonneg fun f _ => mul_nonneg (μ.pos _) (sum_nonneg fun k _ =>
    pair_nn v (S.mean_nn f k) (T.mean_nn f k))

omit [Nonempty X] [Fintype F] [Fintype L] in
theorem right_sum (hv : sq v = 1) (f : F) :
    (∑ k, pair v 1 (T.mean f k)) ≤ 1 := by
  rw [← pair_sum_r]
  exact (pair_le_r v (PosSemidef.one.nonneg) (T.mean_sum f)).trans (by rw [pair_one,hv])

omit [Nonempty Y] [Fintype F] [Fintype R] in
theorem left_sum (hv : sq v = 1) (f : F) :
    (∑ k, pair v (S.mean f k) 1) ≤ 1 := by
  rw [← pair_sum_l]
  exact (pair_le_l v (S.mean_sum f) (PosSemidef.one.nonneg)).trans (by rw [pair_one,hv])

theorem pass_le (hv : sq v = 1) : pass μ S T v ≤ 1 := by
  refine le_trans (b := ∑ f, μ.w f) ?_ μ.total.le
  refine sum_le_sum fun f _ => mul_le_of_le_one_right (μ.pos _) ?_
  refine le_trans ?_ (right_sum T v hv f)
  refine sum_le_sum fun k _ => pair_le_l v ?_ (T.mean_nn f k)
  exact S.effects_le (.inl (f,k))

omit [Nonempty X] in
theorem shift_l (hv : sq v = 1) (x : X) (D : F → K → Op ι)
    (hd : ∀ f k, D f k ≤ S.coeff x • (1 - S.mean f k)) :
    (∑ f, μ.w f * ∑ k, pair v (D f k) (T.mean f k)) ≤ S.coeff x * (1 - pass μ S T v) := by
  have hn : 0 ≤ S.coeff x := by
    haveI : Nonempty F := by
      by_contra! h
      have ht := μ.total
      simp at ht
    exact (S.design (Classical.arbitrary F) x).nn.trans (S.bound _ x)
  refine charge μ (fun f k => pair v 1 (T.mean f k))
    (fun f k => pair v (S.mean f k) (T.mean f k)) _ hn ?_ (right_sum T v hv)
  intro f k
  exact (pair_le_l v (hd f k) (T.mean_nn f k)).trans_eq (by rw [pair_smul_l, pair_sub_l])

omit [Nonempty Y] in
theorem shift_r (hv : sq v = 1) (y : Y) (D : F → K → Op κ)
    (hd : ∀ f k, D f k ≤ T.coeff y • (1 - T.mean f k)) :
    (∑ f, μ.w f * ∑ k, pair v (S.mean f k) (D f k)) ≤ T.coeff y * (1 - pass μ S T v) := by
  have hn : 0 ≤ T.coeff y := by
    haveI : Nonempty F := by
      by_contra! h
      have ht := μ.total
      simp at ht
    exact (T.design (Classical.arbitrary F) y).nn.trans (T.bound _ y)
  refine charge μ (fun f k => pair v (S.mean f k) 1)
    (fun f k => pair v (S.mean f k) (T.mean f k)) _ hn ?_ (left_sum S v hv)
  intro f k
  exact (pair_le_r v (S.mean_nn f k) (hd f k)).trans_eq (by rw [pair_smul_r, pair_sub_r])

#print axioms pass_le
#print axioms shift_l
#print axioms shift_r
end MIPStar.Connes.Dinur.BridgeJoin
