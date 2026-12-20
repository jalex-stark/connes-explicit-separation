import LeanMipstar.NPA.Algebra

/-!
# Soundness of sum-of-squares certificates

A commuting-operator strategy `S` gives a *-representation `NPA.rep S` of the algebra of the game
which kills the relations and maps the sum-of-squares cone to positive operators. Hence a
certificate `r - Φ_G ∈ cone` bounds the winning probability of every strategy by `r`.
-/

open scoped InnerProductSpace ComplexConjugate

namespace MIPStar
namespace NPA

variable {X Y A B : Type} [Fintype A] [Fintype B]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator assigned to a generator by a strategy. -/
def genOp (S : CoStrategy X Y A B H) : Gen X Y A B → (H →L[ℂ] H)
  | .e x a => S.alice x a
  | .f y b => S.bob y b

/-- The representation of the algebra of the game defined by a commuting-operator strategy. -/
noncomputable def rep (S : CoStrategy X Y A B H) : Alg X Y A B →ₐ[ℂ] (H →L[ℂ] H) :=
  MonoidAlgebra.lift ℂ (H →L[ℂ] H) _ (FreeMonoid.lift (genOp S))

theorem rep_e (S : CoStrategy X Y A B H) (x : X) (a : A) : rep S (e x a) = S.alice x a := by
  simp [rep, e, genOp]

theorem rep_f (S : CoStrategy X Y A B H) (y : Y) (b : B) : rep S (f y b) = S.bob y b := by
  simp [rep, f, genOp]

theorem genOp_selfAdjoint (S : CoStrategy X Y A B H) (g : Gen X Y A B) :
    star (genOp S g) = genOp S g := by
  cases g with
  | e x a => exact (S.alice_pos x a).isSelfAdjoint
  | f y b => exact (S.bob_pos y b).isSelfAdjoint

theorem star_lift_word (S : CoStrategy X Y A B H) (w : FreeMonoid (Gen X Y A B)) :
    star (FreeMonoid.lift (genOp S) w) = FreeMonoid.lift (genOp S) w.reverse := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    show star (FreeMonoid.lift (genOp S) 1) = FreeMonoid.lift (genOp S) 1
    rw [map_one, star_one]
  | mul_of g w ih =>
    rw [map_mul, StarMul.star_mul, ih, FreeMonoid.reverse_mul, map_mul, FreeMonoid.reverse_of,
      FreeMonoid.lift_eval_of, genOp_selfAdjoint]

theorem rep_star (S : CoStrategy X Y A B H) (p : Alg X Y A B) :
    rep S (star p) = star (rep S p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp [Alg.star_zero]
  | add p q hp hq => rw [Alg.star_add, map_add, map_add, hp, hq, star_add]
  | single w c =>
    rw [Alg.star_single]
    simp only [rep, MonoidAlgebra.lift_single, star_smul, star_lift_word]

theorem relIdeal_le_ker (S : CoStrategy X Y A B H) :
    relIdeal X Y A B ≤ TwoSidedIdeal.ker (rep S) := by
  rw [relIdeal, TwoSidedIdeal.span_le]
  rintro m ((⟨x, rfl⟩ | ⟨y, rfl⟩) | ⟨⟨x, a, y, b⟩, rfl⟩) <;>
    simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, map_sum, map_one, map_mul,
      rep_e, rep_f, S.alice_sum, S.bob_sum, S.comm, sub_self]

theorem rep_eq_zero_of_mem (S : CoStrategy X Y A B H) {i : Alg X Y A B}
    (hi : i ∈ relIdeal X Y A B) : rep S i = 0 :=
  (TwoSidedIdeal.mem_ker _).mp (relIdeal_le_ker S hi)

theorem rep_isPositive_of_mem_sos (S : CoStrategy X Y A B H) {s : Alg X Y A B}
    (hs : s ∈ sos X Y A B) : (rep S s).IsPositive := by
  induction hs using AddSubmonoid.closure_induction with
  | mem m hm =>
    rcases hm with (⟨p, rfl⟩ | ⟨⟨p, x, a⟩, rfl⟩) | ⟨⟨p, y, b⟩, rfl⟩
    · rw [map_mul, rep_star, ContinuousLinearMap.star_eq_adjoint]
      simpa using (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).adjoint_conj (rep S p)
    · rw [map_mul, map_mul, rep_star, ContinuousLinearMap.star_eq_adjoint, rep_e]
      exact (S.alice_pos x a).adjoint_conj (rep S p)
    · rw [map_mul, map_mul, rep_star, ContinuousLinearMap.star_eq_adjoint, rep_f]
      exact (S.bob_pos y b).adjoint_conj (rep S p)
  | zero => simpa using ContinuousLinearMap.isPositive_zero
  | add s t _ _ hs ht => rw [map_add]; exact hs.add ht

/-- The expectation `re ⟪ψ, π(m) ψ⟫` of an element of the algebra in a strategy. -/
noncomputable def expect (S : CoStrategy X Y A B H) (m : Alg X Y A B) : ℝ :=
  (⟪S.ψ, rep S m S.ψ⟫_ℂ).re

theorem expect_add (S : CoStrategy X Y A B H) (m n : Alg X Y A B) :
    expect S (m + n) = expect S m + expect S n := by
  simp [expect, inner_add_right]

theorem expect_sub (S : CoStrategy X Y A B H) (m n : Alg X Y A B) :
    expect S (m - n) = expect S m - expect S n := by
  simp [expect, inner_sub_right]

theorem expect_real_smul_one (S : CoStrategy X Y A B H) (r : ℝ) :
    expect S ((r : ℂ) • 1) = r := by
  rw [expect, map_smul, map_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    inner_smul_right, inner_self_eq_norm_sq_to_K, S.norm_ψ]
  simp

theorem expect_nonneg_of_mem_cone (S : CoStrategy X Y A B H) {m : Alg X Y A B}
    (hm : m ∈ cone X Y A B) : 0 ≤ expect S m := by
  obtain ⟨s, hs, i, hi, rfl⟩ := hm
  rw [expect_add]
  have : expect S i = 0 := by simp [expect, rep_eq_zero_of_mem S hi]
  rw [this, add_zero]
  exact (rep_isPositive_of_mem_sos S hs).re_inner_nonneg_right S.ψ

variable [Fintype X] [Fintype Y]

theorem expect_gamePoly (G : Game X Y A B) (S : CoStrategy X Y A B H) :
    expect S (gamePoly G) = G.winProb S.corr := by
  simp only [expect, gamePoly, Game.winProb, CoStrategy.corr, map_sum, map_smul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right,
    Complex.re_sum, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [rep_e, rep_f]

/-- **Soundness of certificates.** If `0 ≤ r` and `r • 1 - Φ_G` lies in the cone `M`, the
commuting-operator value of `G` is at most `r`. The hypothesis `0 ≤ r` matters only for degenerate
games (a question with an empty answer set makes the ideal the whole algebra, while the value is
`0` by convention). -/
theorem _root_.MIPStar.Game.coValue_le_of_cert (G : Game X Y A B) {r : ℝ} (hr : 0 ≤ r)
    (h : (r : ℂ) • (1 : Alg X Y A B) - gamePoly G ∈ cone X Y A B) : G.coValue ≤ r := by
  refine G.coValue_le hr fun H _ _ _ S => ?_
  have := expect_nonneg_of_mem_cone S h
  rw [expect_sub, expect_real_smul_one, expect_gamePoly] at this
  linarith

end NPA
end MIPStar
