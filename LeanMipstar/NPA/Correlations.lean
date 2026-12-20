import LeanMipstar.NPA.GNS

/-!
# Compactness of commuting correlations and attainment of the commuting value

Ji–Natarajan–Vidick–Wright–Yuen, `eq:commuting` and `eq:corr-sets-chain`. We use the
project's two possibly different question sets and answer sets. The topology is that of
pointwise convergence. The closure defining `qa` is taken over finite-dimensional strategies.

The algebraic states of `NPA.GNS` form a compact set in the product topology. Each coordinate
is bounded by the order-unit property, and the state conditions are closed. Evaluating the
states on words of length two gives exactly the commuting correlations by GNS.
-/

namespace MIPStar

open scoped InnerProductSpace

variable {X Y A B : Type} [Fintype A] [Fintype B]

namespace NPA

/-- The state of the game algebra associated to a strategy in `eq:commuting`. -/
noncomputable def strategyState {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : CoStrategy X Y A B H) : State X Y A B where
  L :=
    { toFun := expect S
      map_add' := expect_add S
      map_smul' := by
        intro r u
        change expect S (r • u) = r * expect S u
        rw [real_smul_eq, expect, map_smul, ContinuousLinearMap.smul_apply, inner_smul_right,
          Complex.re_ofReal_mul]
        rfl }
  nonneg _ := expect_nonneg_of_mem_cone S
  skew k hk := by
    have he : expect S (star k) = expect S k := by
      rw [expect, rep_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      exact inner_re_symm (𝕜 := ℂ) _ _
    rw [hk, show expect S (-k) = -expect S k by simp [expect]] at he
    change expect S k = 0
    linarith
  one := by
    change expect S 1 = 1
    simpa using expect_real_smul_one S 1

private theorem state_bounds (p : Alg X Y A B) :
    ∃ r : ℝ, ∀ s : State X Y A B, -r ≤ s.L p ∧ s.L p ≤ r := by
  obtain ⟨hsa, hsk, hd⟩ := sa_skew_decomp p
  obtain ⟨r, hp, hm⟩ := exists_orderUnit hsa
  refine ⟨r, fun s => ?_⟩
  have hlo := s.nonneg _ hp
  have hhi := s.nonneg _ hm
  rw [map_add, s.L_real_smul, s.one, mul_one] at hlo
  rw [map_sub, s.L_real_smul, s.one, mul_one] at hhi
  rw [hd, map_add, s.skew _ hsk, add_zero]
  exact ⟨neg_le_iff_add_nonneg'.mpr hlo, sub_nonneg.mp hhi⟩

/-- Algebraic states form a compact set of real-valued functions on the game algebra.
This is the compactness step for `eq:commuting`. -/
theorem isCompact_states (X Y A B : Type) [Fintype A] [Fintype B] :
    IsCompact (Set.range fun s : State X Y A B => ⇑s.L) := by
  choose r hr using fun p : Alg X Y A B => state_bounds p
  refine (isCompact_Icc (a := -r) (b := r)).of_isClosed_subset ?_ ?_
  · apply isClosed_of_closure_subset
    intro L hL
    have eq (u v : (Alg X Y A B → ℝ) → ℝ) (hu : Continuous u) (hv : Continuous v)
        (h : ∀ s : State X Y A B, u s.L = v s.L) : u L = v L := by
      exact Set.EqOn.closure (by rintro _ ⟨s, rfl⟩; exact h s) hu hv hL
    refine ⟨⟨⟨⟨L, ?_⟩, ?_⟩, ?_, ?_, ?_⟩, rfl⟩
    · exact fun p q => eq (fun l => l (p + q)) (fun l => l p + l q)
        (by fun_prop) (by fun_prop) fun s => map_add s.L p q
    · exact fun c p => eq (fun l => l (c • p)) (fun l => c * l p)
        (by fun_prop) (by fun_prop) fun s => map_smul s.L c p
    · intro p hp
      have closed : IsClosed {l : Alg X Y A B → ℝ | 0 ≤ l p} :=
        isClosed_le continuous_const (continuous_apply p)
      refine closure_minimal ?_ closed hL
      rintro _ ⟨s, rfl⟩
      exact s.nonneg p hp
    · exact fun k hk => eq (fun l => l k) (fun _ => 0)
        (continuous_apply k) continuous_const fun s => s.skew k hk
    · exact eq (fun l => l 1) (fun _ => 1) (continuous_apply 1) continuous_const fun s => s.one
  · rintro _ ⟨s, rfl⟩
    exact ⟨fun p => (hr p s).1, fun p => (hr p s).2⟩

end NPA

namespace Tsirelson

variable (X Y A B) in
/-- `C_q` of `eq:corr-sets-chain`, the finite-dimensional case of `eq:spatial`. -/
def q : Set (Corr X Y A B) :=
  {p | ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
    (_ : DecidableEq ιB) (S : QStrategy X Y A B ιA ιB), S.corr = p}

variable (X Y A B) in
/-- `C_qa` of `eq:corr-sets-chain`, the closure of finite-dimensional correlations. -/
def qa : Set (Corr X Y A B) := closure (q X Y A B)

variable (X Y A B) in
/-- `C_qc` of `eq:commuting` with the same Hilbert-space convention as `Game.coValue`. -/
def qc : Set (Corr X Y A B) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (S : CoStrategy X Y A B H), S.corr = p}

open NPA in
/-- The commuting correlation set of `eq:commuting` is compact. -/
theorem isCompact_qc : IsCompact (qc X Y A B) := by
  let readout (L : Alg X Y A B → ℝ) : Corr X Y A B := fun x y a b => L (e x a * f y b)
  have h : qc X Y A B = readout '' (Set.range fun s : State X Y A B => ⇑s.L) := by
    ext p
    constructor
    · rintro ⟨H, _, _, _, S, rfl⟩
      refine ⟨_, ⟨strategyState S, rfl⟩, ?_⟩
      funext x y a b
      change expect S (e x a * f y b) = _
      rw [expect, map_mul, rep_e, rep_f]
      rfl
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s.H, inferInstance, inferInstance, inferInstance, s.strategy,
        funext fun x => funext fun y => funext fun a => funext fun b => s.strategy_corr x y a b⟩
  rw [h]
  exact (isCompact_states X Y A B).image (by unfold readout; fun_prop)

/-- The last inclusion in `eq:corr-sets-chain`. -/
theorem qa_subset_qc [Finite X] [Finite Y] : qa X Y A B ⊆ qc X Y A B := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  refine closure_minimal ?_ isCompact_qc.isClosed
  rintro _ ⟨_, _, _, _, _, _, S, rfl⟩
  exact ⟨_, _, _, _, S.toCo, S.corr_toCo⟩

end Tsirelson

open Tsirelson
variable [Fintype X] [Fintype Y]

/-- Winning probability is continuous in the coordinates of `eq:commuting`. -/
theorem Game.continuous_winProb (G : Game X Y A B) : Continuous G.winProb := by
  unfold winProb
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ =>
    continuous_const.mul (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_)
  exact continuous_if_const _ (fun _ => by fun_prop) fun _ => continuous_const

/-- Passing from `C_q` to `C_qa` in `eq:corr-sets-chain` preserves every game-value bound. -/
theorem Game.winProb_le_qValue_of_mem_qa (G : Game X Y A B) {p : Corr X Y A B}
    (hp : p ∈ qa X Y A B) : G.winProb p ≤ G.qValue := by
  refine closure_minimal ?_ (isClosed_le G.continuous_winProb continuous_const) hp
  rintro _ ⟨_, _, _, _, _, _, S, rfl⟩
  exact G.le_qValue S

/-- The supremum over `eq:commuting` is attained for every game with nonempty answer sets. -/
theorem Game.coValue_attained (G : Game X Y A B) [Nonempty A] [Nonempty B] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (S : CoStrategy X Y A B H), G.winProb S.corr = G.coValue := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  let T := (QStrategy.ofDet (fun _ : X => a) (fun _ : Y => b)).toCo
  have hne : (qc X Y A B).Nonempty := ⟨T.corr, _, _, _, _, T, rfl⟩
  obtain ⟨_, ⟨H, i, j, k, S, rfl⟩, hmax⟩ :=
    isCompact_qc.exists_isMaxOn hne G.continuous_winProb.continuousOn
  refine ⟨H, i, j, k, S, le_antisymm (G.le_coValue S) ?_⟩
  exact G.coValue_le (G.winProb_nonneg S.corr_isProb) fun H' i' j' k' S' =>
    hmax ⟨H', i', j', k', S', rfl⟩

end MIPStar
