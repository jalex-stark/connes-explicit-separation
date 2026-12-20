import LeanMipstar.NPA.Sound
import LeanMipstar.NPA.Separation

/-!
# The GNS construction

A `NPA.State` is a real functional on the algebra of the game which is nonnegative on the cone,
zero on skew-adjoint elements, and `1` at `1`. Its complex-linear extension `φ` defines a
positive semidefinite form `⟪p, q⟫ = φ (p* q)` on the algebra (the type synonym `State.PreH`);
the Hilbert space `State.H` is its completion. Left multiplication is bounded because the cone is
Archimedean, so it extends to `H`, and the images of the generators form a commuting-operator
strategy `State.strategy` with state `[1]` whose winning probability is `L Φ_G`.
-/

open scoped InnerProductSpace ComplexConjugate
open UniformSpace

namespace MIPStar
namespace NPA

variable {X Y A B : Type} [Fintype A] [Fintype B]

/-- A state on the algebra of the game: a real functional, nonnegative on the cone, zero on
skew-adjoint elements, with value `1` at `1`. -/
structure State (X Y A B : Type) [Fintype A] [Fintype B] where
  /-- The functional. -/
  L : Alg X Y A B →ₗ[ℝ] ℝ
  nonneg : ∀ m ∈ cone X Y A B, 0 ≤ L m
  skew : ∀ k, star k = -k → L k = 0
  one : L 1 = 1

namespace State

variable (s : State X Y A B)

theorem L_ideal {i : Alg X Y A B} (hi : i ∈ relIdeal X Y A B) : s.L i = 0 := by
  have h1 := s.nonneg i (relIdeal_subset_cone hi)
  have h2 := s.nonneg (-i) (relIdeal_subset_cone (TwoSidedIdeal.neg_mem _ hi))
  rw [map_neg] at h2
  linarith

theorem L_star (p : Alg X Y A B) : s.L (star p) = s.L p := by
  have : s.L (p - star p) = 0 := s.skew _ (by rw [star_sub, star_star, neg_sub])
  rw [map_sub] at this
  linarith

theorem L_real_smul (c : ℝ) (p : Alg X Y A B) : s.L ((c : ℂ) • p) = c * s.L p := by
  rw [← real_smul_eq, map_smul, smul_eq_mul]

/-- The complex-linear extension of the state. -/
noncomputable def φ : Alg X Y A B →ₗ[ℂ] ℂ := LinearMap.extendTo𝕜' s.L

theorem φ_apply (p : Alg X Y A B) :
    s.φ p = (s.L p : ℂ) - Complex.I * (s.L (Complex.I • p) : ℂ) := rfl

theorem re_φ (p : Alg X Y A B) : (s.φ p).re = s.L p := by
  rw [φ_apply]; simp

theorem φ_star (p : Alg X Y A B) : s.φ (star p) = conj (s.φ p) := by
  have h : Complex.I • star p = -star (Complex.I • p) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]
  rw [φ_apply, φ_apply, h, map_neg, s.L_star, s.L_star]
  simp [map_sub, Complex.conj_ofReal]

/-- The pre-Hilbert space of the GNS construction: a type synonym of the algebra. -/
def PreH (_s : State X Y A B) : Type := Alg X Y A B

noncomputable instance : AddCommGroup s.PreH := inferInstanceAs (AddCommGroup (Alg X Y A B))
noncomputable instance : Module ℂ s.PreH := inferInstanceAs (Module ℂ (Alg X Y A B))

/-- Into the pre-Hilbert space. -/
def toPre (p : Alg X Y A B) : s.PreH := p

/-- Out of the pre-Hilbert space. -/
def ofPre (x : s.PreH) : Alg X Y A B := x

/-- The semi-inner product `⟪p, q⟫ = φ (p* q)`. -/
noncomputable def core : PreInnerProductSpace.Core ℂ s.PreH where
  inner x y := s.φ (star (s.ofPre x) * s.ofPre y)
  conj_inner_symm x y := by
    change conj (s.φ (star (s.ofPre y) * s.ofPre x)) = s.φ (star (s.ofPre x) * s.ofPre y)
    rw [← s.φ_star, star_mul, star_star]
  re_inner_nonneg x := by
    change 0 ≤ (s.φ (star (s.ofPre x) * s.ofPre x)).re
    rw [re_φ]; exact s.nonneg _ (sos_subset_cone (mem_sos_star_mul _))
  add_left x y z := by
    change s.φ (star (s.ofPre x + s.ofPre y) * s.ofPre z) = _
    rw [star_add, add_mul, map_add]
  smul_left x y r := by
    change s.φ (star (r • s.ofPre x) * s.ofPre y) = _
    rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def]

noncomputable instance : SeminormedAddCommGroup s.PreH :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := s.core)

noncomputable instance : InnerProductSpace ℂ s.PreH := InnerProductSpace.ofCore s.core

theorem inner_pre (x y : s.PreH) : ⟪x, y⟫_ℂ = s.φ (star (s.ofPre x) * s.ofPre y) := rfl

theorem norm_pre_sq (x : s.PreH) : ‖x‖ ^ 2 = s.L (star (s.ofPre x) * s.ofPre x) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_pre, re_φ]

/-- A nonnegative bound for left multiplication by `p`. -/
noncomputable def bnd (p : Alg X Y A B) : ℝ := Classical.choose (IsBdd.nonneg (exists_bound p))

theorem bnd_spec (p : Alg X Y A B) :
    0 ≤ bnd p ∧ ((bnd p : ℝ) : ℂ) • 1 - star p * p ∈ cone X Y A B :=
  Classical.choose_spec (IsBdd.nonneg (exists_bound p))

/-- Left multiplication by `p` on the pre-Hilbert space, as a linear map. -/
noncomputable def leftMulLin (p : Alg X Y A B) : s.PreH →ₗ[ℂ] s.PreH where
  toFun x := s.toPre (p * s.ofPre x)
  map_add' x y := mul_add p (s.ofPre x) (s.ofPre y)
  map_smul' c x := mul_smul_comm c p (s.ofPre x)

theorem norm_leftMul_le (p : Alg X Y A B) (x : s.PreH) :
    ‖s.leftMulLin p x‖ ≤ Real.sqrt (bnd p) * ‖x‖ := by
  obtain ⟨h0, hN⟩ := bnd_spec p
  have hc := s.nonneg _ (cone_conj (s.ofPre x) hN)
  have hexp : star (s.ofPre x) * (((bnd p : ℝ) : ℂ) • 1 - star p * p) * s.ofPre x =
      ((bnd p : ℝ) : ℂ) • (star (s.ofPre x) * s.ofPre x) -
        star (p * s.ofPre x) * (p * s.ofPre x) := by
    rw [star_mul, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc]
    simp only [mul_assoc]
  rw [hexp, map_sub, s.L_real_smul] at hc
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt h0, norm_pre_sq, norm_pre_sq]
  change s.L (star (p * s.ofPre x) * (p * s.ofPre x)) ≤ _
  linarith

/-- Left multiplication by `p`, as a bounded operator on the pre-Hilbert space. -/
noncomputable def leftMul (p : Alg X Y A B) : s.PreH →L[ℂ] s.PreH :=
  (s.leftMulLin p).mkContinuous (Real.sqrt (bnd p)) (s.norm_leftMul_le p)

/-- The GNS Hilbert space. -/
abbrev H : Type := Completion s.PreH

/-- The GNS representation. -/
noncomputable def π (p : Alg X Y A B) : s.H →L[ℂ] s.H := (s.leftMul p).completion

theorem π_coe (p : Alg X Y A B) (x : s.PreH) :
    s.π p (x : s.H) = ((s.toPre (p * s.ofPre x) : s.PreH) : s.H) := by
  rw [π, ContinuousLinearMap.completion_apply_coe]; rfl

theorem π_ext {T U : s.H →L[ℂ] s.H} (h : ∀ x : s.PreH, T x = U x) : T = U := by
  ext z
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq T.continuous U.continuous
  | ih x => exact h x

theorem coe_eq_zero_of_mem {i : Alg X Y A B} (hi : i ∈ relIdeal X Y A B) :
    ((s.toPre i : s.PreH) : s.H) = 0 := by
  rw [← norm_eq_zero, Completion.norm_coe]
  have : ‖s.toPre i‖ ^ 2 = 0 := by
    rw [norm_pre_sq]
    exact s.L_ideal (TwoSidedIdeal.mul_mem_left _ _ _ hi)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

theorem π_ideal {i : Alg X Y A B} (hi : i ∈ relIdeal X Y A B) : s.π i = 0 :=
  s.π_ext fun x => by
    rw [π_coe, ContinuousLinearMap.zero_apply]
    exact s.coe_eq_zero_of_mem (TwoSidedIdeal.mul_mem_right _ _ _ hi)

theorem π_add (p q : Alg X Y A B) : s.π (p + q) = s.π p + s.π q :=
  s.π_ext fun x => by
    rw [ContinuousLinearMap.add_apply, π_coe, π_coe, π_coe, ← Completion.coe_add]
    congr 1
    exact add_mul p q (s.ofPre x)

theorem π_zero : s.π 0 = 0 :=
  s.π_ext fun x => by
    rw [π_coe, ContinuousLinearMap.zero_apply, ← Completion.coe_zero]
    congr 1
    exact zero_mul (s.ofPre x)

theorem π_mul (p q : Alg X Y A B) : s.π (p * q) = s.π p * s.π q :=
  s.π_ext fun x => by
    rw [ContinuousLinearMap.mul_apply, π_coe, π_coe, π_coe]
    congr 1
    exact mul_assoc p q (s.ofPre x)

theorem π_one : s.π 1 = 1 :=
  s.π_ext fun x => by
    rw [π_coe, ContinuousLinearMap.one_apply]
    congr 1
    exact one_mul (s.ofPre x)

/-- `π` as an additive monoid homomorphism. -/
noncomputable def πHom : Alg X Y A B →+ (s.H →L[ℂ] s.H) where
  toFun := s.π
  map_zero' := s.π_zero
  map_add' := s.π_add

theorem π_sum {ι : Type*} (t : Finset ι) (g : ι → Alg X Y A B) :
    s.π (∑ i ∈ t, g i) = ∑ i ∈ t, s.π (g i) :=
  map_sum s.πHom g t

theorem π_eq_of_sub_mem {p q : Alg X Y A B} (h : p - q ∈ relIdeal X Y A B) : s.π p = s.π q := by
  have := s.π_add (p - q) q
  rw [sub_add_cancel, s.π_ideal h, zero_add] at this
  exact this

theorem π_star (p : Alg X Y A B) : s.π (star p) = ContinuousLinearMap.adjoint (s.π p) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    rw [π_coe, π_coe, Completion.inner_coe, Completion.inner_coe, inner_pre, inner_pre]
    change s.φ (star (star p * s.ofPre x) * s.ofPre y) = s.φ (star (s.ofPre x) * (p * s.ofPre y))
    rw [star_mul, star_star, mul_assoc]

theorem π_isPositive {P : Alg X Y A B} (hP : star P = P)
    (hpos : ∀ q, star q * P * q ∈ sos X Y A B) : (s.π P).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun z => ?_⟩
  · change star (s.π P) = s.π P
    rw [ContinuousLinearMap.star_eq_adjoint, ← π_star, hP]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    induction z using Completion.induction_on with
    | hp => exact isClosed_le continuous_const (by fun_prop)
    | ih x =>
      rw [π_coe, Completion.inner_coe, inner_pre, RCLike.re_to_complex, re_φ]
      change 0 ≤ s.L (star (P * s.ofPre x) * s.ofPre x)
      rw [star_mul, hP, mul_assoc, ← mul_assoc]
      exact s.nonneg _ (sos_subset_cone (hpos _))

/-- The state vector `[1]`. -/
noncomputable def ψ : s.H := ((s.toPre 1 : s.PreH) : s.H)

theorem norm_ψ : ‖s.ψ‖ = 1 := by
  rw [ψ, Completion.norm_coe]
  have : ‖s.toPre 1‖ ^ 2 = 1 := by
    rw [norm_pre_sq]; change s.L (star 1 * 1) = 1; rw [star_one, mul_one, s.one]
  have h0 := norm_nonneg (s.toPre 1)
  nlinarith [this]

/-- The commuting-operator strategy of the GNS construction. -/
noncomputable def strategy : CoStrategy X Y A B s.H where
  ψ := s.ψ
  norm_ψ := s.norm_ψ
  alice x a := s.π (e x a)
  bob y b := s.π (f y b)
  alice_pos x a := s.π_isPositive (star_e x a) fun q => mem_sos_e q x a
  bob_pos y b := s.π_isPositive (star_f y b) fun q => mem_sos_f q y b
  alice_sum x := by
    rw [← s.π_sum, ← s.π_one]
    exact s.π_eq_of_sub_mem (TwoSidedIdeal.subset_span (Or.inl (Or.inl ⟨x, rfl⟩)))
  bob_sum y := by
    rw [← s.π_sum, ← s.π_one]
    exact s.π_eq_of_sub_mem (TwoSidedIdeal.subset_span (Or.inl (Or.inr ⟨y, rfl⟩)))
  comm x y a b := by
    rw [← s.π_mul, ← s.π_mul]
    exact s.π_eq_of_sub_mem (TwoSidedIdeal.subset_span (Or.inr ⟨(x, a, y, b), rfl⟩))

theorem strategy_corr (x : X) (y : Y) (a : A) (b : B) :
    s.strategy.corr x y a b = s.L (e x a * f y b) := by
  change (⟪s.ψ, s.π (e x a) (s.π (f y b) s.ψ)⟫_ℂ).re = _
  rw [ψ, π_coe, π_coe, Completion.inner_coe, inner_pre, re_φ]
  change s.L (star 1 * (e x a * (f y b * 1))) = _
  rw [star_one, one_mul, mul_one]

theorem winProb_strategy [Fintype X] [Fintype Y] (G : Game X Y A B) :
    G.winProb s.strategy.corr = s.L (gamePoly G) := by
  simp only [Game.winProb, gamePoly, map_sum, s.L_real_smul, strategy_corr]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [strategy_corr]

end State

end NPA
end MIPStar
