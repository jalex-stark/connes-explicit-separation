import Connes.GapFormal.FactorsGame
import Connes.Dinur.BridgeJoin.PowerGame

/-! Dinur/paper/game.tex and paper/hybrid.tex. Use a common list of questions
with synchronous opposite copies. Perfect play means support on the predicate
at every cell. The list is backed by genuine commuting strategies (sec:input). -/
noncomputable section
namespace MIPStar.GapFormal

section
open scoped InnerProductSpace ComplexOrder Classical
open Finset
set_option maxHeartbeats 1000000

/-- The fine answer agrees with its mirror on the shared state. -/
structure Synchronous (Z D : Type) [Fintype D] where
  corr : Corr Z Z D D
  qc_mem : corr ∈ plays Z Z D D
  agree : ∀ z a b, corr z z a b ≠ 0 → a = b

/-- The fine alphabet may include unused coordinates. Local readouts recover the two answer
types. The witnesses are shared across all cells. -/
def Mirrors {X Y A B : Type} (V : X → Y → A → B → Bool) : Prop :=
  ∃ (Z D : Type) (_ : Fintype D) (S : Synchronous Z D) (l : X → Z) (r : Y → Z)
    (f : X → D → A) (g : Y → D → B),
    ∀ x y a b, S.corr (l x) (r y) a b ≠ 0 → V x y (f x a) (g y b) = true

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X Y A B Z D : Type} [Fintype A] [Fintype B] [Fintype D]

/-- Group fine measurement effects by a deterministic answer. -/
private def groupOut (f : D → A) (M : D → H →L[ℂ] H) (a : A) :=
  ∑ d, if f d = a then M d else 0

omit [Fintype A] in
/-- Grouped effects are positive. -/
private lemma group_pos (f : D → A) {M : D → H →L[ℂ] H} (h : ∀ d, (M d).IsPositive) (a : A) :
    (groupOut f M a).IsPositive := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mp
  refine sum_nonneg fun d _ => ?_
  split_ifs
  · exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (h d)
  · exact le_rfl

omit [CompleteSpace H] in
/-- The grouped effects sum to the identity. -/
private lemma group_total (f : D → A) {M : D → H →L[ℂ] H} (h : ∑ d, M d = 1) :
    ∑ a, groupOut f M a = 1 := by
  unfold groupOut
  rw [sum_comm]
  simpa using h

/-- Postprocess each side of a commuting strategy locally. -/
private def localOut (T : CoStrategy Z Z D D H) (l : X → Z) (r : Y → Z)
    (f : X → D → A) (g : Y → D → B) : CoStrategy X Y A B H where
  ψ := T.ψ
  norm_ψ := T.norm_ψ
  alice x := groupOut (f x) (T.alice (l x))
  bob y := groupOut (g y) (T.bob (r y))
  alice_pos x := group_pos _ (T.alice_pos _)
  bob_pos y := group_pos _ (T.bob_pos _)
  alice_sum x := group_total _ (T.alice_sum _)
  bob_sum y := group_total _ (T.bob_sum _)
  comm x y a b := by
    unfold groupOut
    rw [sum_mul, mul_sum]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp only [T.comm, mul_zero, zero_mul]

/-- Any supported output comes from a supported pair of fine outcomes. -/
private lemma out_support (T : CoStrategy Z Z D D H) (l : X → Z) (r : Y → Z)
    (f : X → D → A) (g : Y → D → B) (x : X) (y : Y) (a : A) (b : B)
    (h : (localOut T l r f g).corr x y a b ≠ 0) :
    ∃ i j, T.corr (l x) (r y) i j ≠ 0 ∧ f x i = a ∧ g y j = b := by
  by_contra! hn
  apply h
  simp only [CoStrategy.corr, localOut, groupOut, ContinuousLinearMap.sum_apply,
    map_sum, inner_sum, Complex.re_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs with e k
  · exact by_contra fun hne => hn _ _ hne e k
  all_goals simp

/-- A cellwise perfect mirrored strategy attains commuting value one in the existing Game API,
under any nonzero total weight. -/
theorem Mirrors.co_one [Fintype X] [Fintype Y] (G : Game X Y A B)
    (h : Mirrors G.V) (ht : G.total ≠ 0) : G.coValue = 1 := by
  obtain ⟨Z',D',_,S,l,r,f,g,win⟩ := h
  obtain ⟨H',_,_,_,T,he⟩ := S.qc_mem
  let R := localOut T l r f g
  have pass (x y a b) : (if G.V x y a b then R.corr x y a b else 0) = R.corr x y a b := by
    by_cases hs : R.corr x y a b = 0
    · simp [hs]
    obtain ⟨i,j,hij,rfl,rfl⟩ := out_support T l r f g x y a b hs
    rw [he] at hij
    exact if_pos (win x y i j hij)
  refine le_antisymm G.coValue_le_one (le_trans ?_ (G.le_coValue R))
  simp only [Game.winProb, pass, R.corr_isProb.sum_eq_one, mul_one, G.sum_μ ht, le_refl]

/-- Simultaneous queries to independent copies retain all the fine mirrors. The same copy must
appear at the same position on both sides. -/
def Synchronous.pow (S : Synchronous Z D) (n : ℕ) :
    Synchronous (Fin n → Z) (Fin n → D) where
  corr := Game.prodCorr S.corr n
  qc_mem := Independent.product (n:=n) (X:=fun _ => Z) (Y:=fun _ => Z)
    (A:=fun _ => D) (B:=fun _ => D) (fun _ => S.corr) (fun _ => S.qc_mem)
  agree z a b h := by
    funext i
    apply S.agree (z i)
    exact fun he => h (prod_eq_zero (mem_univ i) he)

/-- An outcome in the support of the product has every coordinate in the original support. -/
theorem Synchronous.proj (S : Synchronous Z D) {n : ℕ}
    {x y : Fin n → Z} {a b : Fin n → D} (h : (S.pow n).corr x y a b ≠ 0)
    (i : Fin n) : S.corr (x i) (y i) (a i) (b i) ≠ 0 :=
  fun he => h (prod_eq_zero (mem_univ i) he)

end

/-! Dinur/paper/hybrid.tex. Combining a string measurement with a controlled
second query on an independent shared state, retaining opposite copies (sec:usesquare). -/
section
open Spatial SchmidtSlice Connes.Amplify
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000

variable {X Y A B Z : Type} [Fintype A] [Fintype B]
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
/-- A controlled tensor measurement sums to the identity. -/
private lemma adaptive_sum (M : A → H →L[ℂ] H) (N : A → B → K →L[ℂ] K)
    (hm : ∑ a, M a = 1) (hn : ∀ a, ∑ b, N a b = 1) :
    ∑ ab : A × B, tensorOp (M ab.1) (N ab.1 ab.2) = 1 := by
  rw [Fintype.sum_prod_type]
  ext z
  induction z using pure_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 => simp
  | ha u v hu hv => rw [map_add, map_add, hu, hv]
  | ht x y =>
    have hx : ∑ a, M a x = x := by rw [← ContinuousLinearMap.sum_apply,hm]; rfl
    have hy (a) : ∑ b, N a b y = y := by rw [← ContinuousLinearMap.sum_apply,hn]; rfl
    simp only [ContinuousLinearMap.sum_apply, pure_apply, ContinuousLinearMap.one_apply]
    have he (a : A) : ∑ b, pureVec (M a x) (N a b y) = pureVec (M a x) y :=
      (map_sum (insertR (M a x)) (fun b => N a b y) Finset.univ).symm.trans
        (congrArg (insertR (M a x)) (hy a))
    simp_rw [he]
    exact (map_sum (insertL y) (fun a => M a x) Finset.univ).symm.trans
      (congrArg (insertL y) hx)

/-- Choose each second question using the corresponding first outcome. -/
private def adapt (S : CoStrategy X X A A H) (T : CoStrategy Y Y B B K)
    (f : Z → X) (g : Z → A → Y) : CoStrategy Z Z (A × B) (A × B) (Space H K) where
  ψ := pureVec S.ψ T.ψ
  norm_ψ := by rw [norm_pure, S.norm_ψ, T.norm_ψ, one_mul]
  alice z a := tensorOp (S.alice (f z) a.1) (T.alice (g z a.1) a.2)
  bob z b := tensorOp (S.bob (f z) b.1) (T.bob (g z b.1) b.2)
  alice_pos _ _ := tensor_pos (S.alice_pos _ _) (T.alice_pos _ _)
  bob_pos _ _ := tensor_pos (S.bob_pos _ _) (T.bob_pos _ _)
  alice_sum z := adaptive_sum (S.alice (f z)) (fun a => T.alice (g z a))
    (S.alice_sum (f z)) (fun a => T.alice_sum (g z a))
  bob_sum z := adaptive_sum (S.bob (f z)) (fun a => T.bob (g z a))
    (S.bob_sum (f z)) (fun a => T.bob_sum (g z a))
  comm _ _ _ _ := tensor_comm (S.comm _ _ _ _) (T.comm _ _ _ _)

/-- A synchronous list can be used as the control for a second synchronous list. Both lists can
act on arbitrary Hilbert spaces. -/
def Synchronous.control (S : Synchronous X A) (T : Synchronous Y B)
    (f : Z → X) (g : Z → A → Y) : Synchronous Z (A × B) where
  corr x y a b := S.corr (f x) (f y) a.1 b.1 * T.corr (g x a.1) (g y b.1) a.2 b.2
  qc_mem := by
    obtain ⟨H',_,_,_,U,hu⟩ := S.qc_mem
    obtain ⟨K',_,_,_,V,hv⟩ := T.qc_mem
    refine ⟨Space H' K',inferInstance,inferInstance,inferInstance,adapt U V f g,?_⟩
    funext x y a b
    simp only [CoStrategy.corr,adapt,pure_apply,pure_inner]
    rw [real_expect U, real_expect V, hu, hv, ← Complex.ofReal_mul, Complex.ofReal_re]
  agree z a b h := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    have he := S.agree _ _ _ h₁
    rw [he] at h₂
    exact Prod.ext he (T.agree _ _ _ h₂)

end

end MIPStar.GapFormal
