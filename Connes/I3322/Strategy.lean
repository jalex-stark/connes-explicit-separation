import Connes.I3322.Reflect
import Connes.I3322.Dilate
import Connes.Amplify.Tensor
import LeanMipstar.NPA.Correlations

/-!
# Every chain is a strategy

Pál and Vértesi's strategy on `ℓ²(ℤ) ⊗ ℓ²(ℤ)` with state `∑ lᵢ eᵢ ⊗ eᵢ` has value `Q c l`. When
`l` has finite support its compression to a finite window is a finite-dimensional strategy
with the same value.
-/

namespace MIPStar.I3322

open scoped InnerProductSpace TensorProduct Kronecker ComplexOrder
open Finset Spatial SchmidtSlice

noncomputable section

/-! ### Spatial strategies -/

/-- A strategy on the completed tensor product of two Hilbert spaces: a unit vector and a
measurement for each question, each acting on one tensor factor. -/
structure SpatialStrategy (X Y A B : Type) [Fintype A] [Fintype B] (HA HB : Type)
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB] where
  /-- The state. -/
  ψ : UniformSpace.Completion (HA ⊗[ℂ] HB)
  norm_ψ : ‖ψ‖ = 1
  /-- Alice's measurements, on the first factor. -/
  alice : X → A → HA →L[ℂ] HA
  /-- Bob's measurements, on the second factor. -/
  bob : Y → B → HB →L[ℂ] HB
  alice_pos : ∀ x a, (alice x a).IsPositive
  bob_pos : ∀ y b, (bob y b).IsPositive
  alice_sum : ∀ x, ∑ a, alice x a = 1
  bob_sum : ∀ y, ∑ b, bob y b = 1

section Spatial

variable {X Y A B : Type} [Fintype A] [Fintype B] {HA HB : Type}
  [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
  [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]

/-- The correlation `p x y a b = ⟨ψ, (A^x_a ⊗ B^y_b) ψ⟩`. -/
def SpatialStrategy.corr (S : SpatialStrategy X Y A B HA HB) : Corr X Y A B :=
  fun x y a b => (⟪S.ψ, tensorOp (S.alice x a) (S.bob y b) S.ψ⟫_ℂ).re

omit [CompleteSpace HA] [CompleteSpace HB] in
theorem tensor_sum_left (p : A → HA →L[ℂ] HA) (h : ∑ a, p a = 1) :
    ∑ a, tensorOp (p a) (1 : HB →L[ℂ] HB) = 1 := by
  have := Connes.Amplify.tensor_sum (J := Unit) p (fun _ => (1 : HB →L[ℂ] HB)) h (by simp)
  simpa using this

omit [CompleteSpace HA] [CompleteSpace HB] in
theorem tensor_sum_right (p : B → HB →L[ℂ] HB) (h : ∑ b, p b = 1) :
    ∑ b, tensorOp (1 : HA →L[ℂ] HA) (p b) = 1 := by
  have := Connes.Amplify.tensor_sum (I := Unit) (fun _ => (1 : HA →L[ℂ] HA)) p (by simp) h
  simpa using this

/-- A spatial strategy is a commuting-operator strategy. -/
def SpatialStrategy.toCo (S : SpatialStrategy X Y A B HA HB) :
    CoStrategy X Y A B (UniformSpace.Completion (HA ⊗[ℂ] HB)) where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x a := tensorOp (S.alice x a) 1
  bob y b := tensorOp 1 (S.bob y b)
  alice_pos x a := Connes.Amplify.tensor_pos (S.alice_pos x a) ContinuousLinearMap.isPositive_one
  bob_pos y b := Connes.Amplify.tensor_pos ContinuousLinearMap.isPositive_one (S.bob_pos y b)
  alice_sum x := tensor_sum_left _ (S.alice_sum x)
  bob_sum y := tensor_sum_right _ (S.bob_sum y)
  comm x y a b := Connes.Amplify.tensor_comm (by rw [mul_one, one_mul]) (by rw [mul_one, one_mul])

theorem SpatialStrategy.corr_toCo (S : SpatialStrategy X Y A B HA HB) : S.toCo.corr = S.corr := by
  funext x y a b
  change (⟪S.ψ, tensorOp (S.alice x a) 1 (tensorOp 1 (S.bob y b) S.ψ)⟫_ℂ).re = _
  rw [product_apply, mul_one, one_mul]
  rfl

end Spatial

/-! ### The six reflections of a chain -/

/-- Pair `i` with `i+1` for even `i`. -/
def σe (i : ℤ) : ℤ := if Even i then i + 1 else i - 1

/-- Pair `i` with `i+1` for odd `i`. -/
def σo (i : ℤ) : ℤ := if Even i then i - 1 else i + 1

theorem σe_even {i : ℤ} (h : Even i) : σe i = i + 1 := if_pos h
theorem σe_odd {i : ℤ} (h : ¬Even i) : σe i = i - 1 := if_neg h
theorem σo_even {i : ℤ} (h : Even i) : σo i = i - 1 := if_pos h
theorem σo_odd {i : ℤ} (h : ¬Even i) : σo i = i + 1 := if_neg h

theorem even_succ {i : ℤ} : Even (i + 1) ↔ ¬Even i := by simp [parity_simps]
theorem even_pred {i : ℤ} : Even (i - 1) ↔ ¬Even i := by simp [parity_simps]

theorem σe_invol (i : ℤ) : σe (σe i) = i := by
  by_cases h : Even i
  · rw [σe_even h, σe_odd (by rw [even_succ]; exact not_not.2 h)]; ring
  · rw [σe_odd h, σe_even (by rw [even_pred]; exact h)]; ring

theorem σo_invol (i : ℤ) : σo (σo i) = i := by
  by_cases h : Even i
  · rw [σo_even h, σo_odd (by rw [even_pred]; exact not_not.2 h)]; ring
  · rw [σo_odd h, σo_even (by rw [even_succ]; exact h)]; ring

variable {c : ℤ → ℝ}

/-- Alice's first two reflections, with `t = ∓1`. -/
def rdA (hc : Lab c) (t : ℝ) (ht : t ^ 2 = 1) : Rd where
  σ := σe
  p i := if Even i then -c i else c (i - 1)
  q i := t * if Even i then s (c i) else s (c (i - 1))
  invol := σe_invol
  p_σ i := by
    by_cases h : Even i
    · rw [σe_even h, if_neg (by rw [even_succ]; exact not_not.2 h), if_pos h]; simp
    · rw [σe_odd h, if_pos (by rw [even_pred]; exact h), if_neg h]
  q_σ i := by
    by_cases h : Even i
    · rw [σe_even h, if_neg (by rw [even_succ]; exact not_not.2 h), if_pos h]; simp
    · rw [σe_odd h, if_pos (by rw [even_pred]; exact h), if_neg h]
  sq i := by split_ifs <;> rw [mul_pow, ht, s_sq (hc _)] <;> ring

/-- Bob's first two reflections, with `t = ∓1`. -/
def rdB (hc : Lab c) (t : ℝ) (ht : t ^ 2 = 1) : Rd where
  σ := σo
  p i := if Even i then -c (i - 1) else c i
  q i := t * if Even i then s (c (i - 1)) else s (c i)
  invol := σo_invol
  p_σ i := by
    by_cases h : Even i
    · rw [σo_even h, if_neg (by rw [even_pred]; exact not_not.2 h), if_pos h]; simp
    · rw [σo_odd h, if_pos (by rw [even_succ]; exact h), if_neg h]; simp
  q_σ i := by
    by_cases h : Even i
    · rw [σo_even h, if_neg (by rw [even_pred]; exact not_not.2 h), if_pos h]
    · rw [σo_odd h, if_pos (by rw [even_succ]; exact h), if_neg h]; simp
  sq i := by split_ifs <;> rw [mul_pow, ht, s_sq (hc _)] <;> ring

/-- The plain exchange along an involution. -/
def swap (σ : ℤ → ℤ) (h : ∀ i, σ (σ i) = i) : Rd where
  σ := σ
  p _ := 0
  q _ := 1
  invol := h
  p_σ _ := by simp
  q_σ _ := rfl
  sq _ := by norm_num

/-- Alice's three reflections. -/
def RA (hc : Lab c) : Fin 3 → Rd :=
  ![rdA hc (-1) (by norm_num), rdA hc 1 (by norm_num), swap σo σo_invol]

/-- Bob's three reflections. -/
def RB (hc : Lab c) : Fin 3 → Rd :=
  ![rdB hc (-1) (by norm_num), rdB hc 1 (by norm_num), swap σe σe_invol]

/-- The Bell functional of the entrywise products of the measurement matrices. -/
theorem bell_ent (hc : Lab c) (i j : ℤ) :
    bell (fun x y a b => (RA hc x).effEnt a i j * (RB hc y).effEnt b i j) =
      (if i = j then d (c (j - 1)) (c j) else 0) + (if i = j + 1 then s (c j) / 2 else 0) +
        (if i = j - 1 then s (c (j - 1)) / 2 else 0) := by
  have n1 : j ≠ j + 1 := by omega
  have n2 : j ≠ j - 1 := by omega
  have n3 : j + 1 ≠ j - 1 := by omega
  have n4 : j - 1 ≠ j + 1 := by omega
  have n5 : j + 1 ≠ j := by omega
  have n6 : j - 1 ≠ j := by omega
  unfold bell
  simp only [Fintype.sum_bool, Rd.effEnt, Rd.ent, RA, RB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, rdA, rdB, swap, if_true, Bool.false_eq_true, if_false]
  by_cases h : Even j
  · rw [σe_even h, σo_even h]
    simp only [h, if_true]
    by_cases h1 : i = j
    · subst h1; simp only [n1, n2, if_true, if_false, d]; ring
    · by_cases h2 : i = j + 1
      · subst h2; simp only [n3, n5, if_true, if_false]; ring
      · by_cases h3 : i = j - 1
        · subst h3; simp only [n4, n6, if_true, if_false]; ring
        · simp only [h1, h2, h3, if_false]; ring
  · rw [σe_odd h, σo_odd h]
    simp only [h, if_false]
    by_cases h1 : i = j
    · subst h1; simp only [n1, n2, if_true, if_false, d]; ring
    · by_cases h2 : i = j + 1
      · subst h2; simp only [n3, n5, if_true, if_false]; ring
      · by_cases h3 : i = j - 1
        · subst h3; simp only [n4, n6, if_true, if_false]; ring
        · simp only [h1, h2, h3, if_false]; ring

theorem hasSum_bell {ι : Type*} {f : ι → Corr (Fin 3) (Fin 3) Bool Bool}
    {p : Corr (Fin 3) (Fin 3) Bool Bool}
    (h : ∀ x y a b, HasSum (fun i => f i x y a b) (p x y a b)) :
    HasSum (fun i => bell (f i)) (bell p) := by
  unfold bell
  have m1 := hasSum_sum (s := univ) fun b _ => h 1 0 true b
  have m2 := hasSum_sum (s := univ) fun a _ => h 0 0 a true
  have m3 := hasSum_sum (s := univ) fun a _ => h 0 1 a true
  exact ((((((((((m1.neg.sub m2).sub (m3.mul_left 2)).add (h 0 0 _ _)).add (h 0 1 _ _)).add
    (h 1 0 _ _)).add (h 1 1 _ _)).sub (h 0 2 _ _)).add (h 1 2 _ _)).sub (h 2 0 _ _)).add
      (h 2 1 _ _))

theorem bell_mul (r : ℝ) (p : Corr (Fin 3) (Fin 3) Bool Bool) :
    bell (fun x y a b => r * p x y a b) = r * bell p := by
  unfold bell; simp only [← mul_sum]; ring

theorem Q_symm {l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) :
    HasSum (fun j => l j * (l j * d (c (j - 1)) (c j) + l (j + 1) * (s (c j) / 2) +
      l (j - 1) * (s (c (j - 1)) / 2))) (Q c l) := by
  have bd (i : ℤ) : |d (c (i - 1)) (c i)| ≤ 3 := by
    rw [abs_le]; exact ⟨d_ge (hc _) (hc _), by linarith [d_nonpos (hc (i - 1)) (hc i)]⟩
  have S0 := hl.mul_bdd bd
  have S1 : Summable fun i => s (c i) * (l i * l (i + 1)) :=
    ((summable_q hc hl).sub S0).congr fun i => by simp [q]
  have S2 : HasSum (fun i => s (c (i - 1)) * (l (i - 1) * l i))
      (∑' i, s (c i) * (l i * l (i + 1))) := by
    have := ((Equiv.subRight (1 : ℤ)).hasSum_iff
      (f := fun i => s (c i) * (l i * l (i + 1)))).mpr S1.hasSum
    refine this.congr_fun fun i => ?_
    simp
  have := (S0.hasSum.add (S1.hasSum.div_const 2)).add (S2.div_const 2)
  rw [show Q c l = _ from S0.tsum_add S1]
  convert this using 1
  · funext j; ring
  · ring

/-- The value of a strategy whose correlation is the quadratic form of the entrywise products. -/
theorem bell_core {l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) {p : Corr (Fin 3) (Fin 3) Bool Bool}
    {g : ℤ → Corr (Fin 3) (Fin 3) Bool Bool}
    (h1 : ∀ x y a b, HasSum (fun j => l j * g j x y a b) (p x y a b))
    (h2 : ∀ j x y a b, HasSum
      (fun i => l i * ((RA hc x).effEnt a i j * (RB hc y).effEnt b i j)) (g j x y a b)) :
    bell p = Q c l := by
  have g' (j : ℤ) : bell (g j) = l j * d (c (j - 1)) (c j) + l (j + 1) * (s (c j) / 2) +
      l (j - 1) * (s (c (j - 1)) / 2) := by
    have a := hasSum_bell (h2 j)
    simp only [bell_mul, bell_ent] at a
    refine a.unique ?_
    have t (k : ℤ) (r : ℝ) : HasSum (fun i => l i * if i = k then r else 0) (l k * r) := by
      convert hasSum_ite_eq k (l k * r) using 1
      funext i
      split_ifs with h
      · rw [h]
      · simp
    convert ((t j _).add (t (j + 1) _)).add (t (j - 1) _) using 1
    funext i; ring
  have b := hasSum_bell h1
  simp only [bell_mul, g'] at b
  exact b.unique (Q_symm hc hl)

/-! ### The spatial strategy -/

/-- The product basis vectors `eᵢ ⊗ eᵢ`. -/
def dv (i : ℤ) : UniformSpace.Completion (L2 ⊗[ℂ] L2) := pureVec (bv i) (bv i)

theorem dv_orthonormal : Orthonormal ℂ dv := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [dv, dv, pure_inner, inner_bv, bv_apply]
  split_ifs <;> simp

theorem exists_state {l : ℤ → ℝ} (hl : Sq l) (hN : N l = 1) :
    ∃ ψ : UniformSpace.Completion (L2 ⊗[ℂ] L2), ‖ψ‖ = 1 ∧
      HasSum (fun i => (l i : ℂ) • dv i) ψ := by
  have hs : Summable fun i => ‖(l i : ℂ)‖ ^ 2 := by simpa [sq_abs] using hl
  let v : L2 := ⟨fun i => (l i : ℂ), L2.mem hs⟩
  have hv : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by
      rw [L2.norm_sq, ← hN]
      refine tsum_congr fun i => ?_
      change ‖(l i : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨dv_orthonormal.orthogonalFamily.linearIsometry v, ?_, ?_⟩
  · rw [LinearIsometry.norm_map, hv]
  · exact dv_orthonormal.orthogonalFamily.hasSum_linearIsometry v

theorem chain_spatial {l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) (hN : N l = 1) :
    ∃ S : SpatialStrategy (Fin 3) (Fin 3) Bool Bool L2 L2, bell S.corr = Q c l := by
  obtain ⟨ψ, h1, hψ⟩ := exists_state hl hN
  let S : SpatialStrategy (Fin 3) (Fin 3) Bool Bool L2 L2 :=
    { ψ := ψ
      norm_ψ := h1
      alice := fun x a => (RA hc x).eff a
      bob := fun y b => (RB hc y).eff b
      alice_pos := fun x a => (RA hc x).eff_pos a
      bob_pos := fun y b => (RB hc y).eff_pos b
      alice_sum := fun x => (RA hc x).eff_sum
      bob_sum := fun y => (RB hc y).eff_sum }
  refine ⟨S, bell_core hc hl
    (g := fun j x y a b => (⟪ψ, tensorOp ((RA hc x).eff a) ((RB hc y).eff b) (dv j)⟫_ℂ).re)
    (fun x y a b => ?_) fun j x y a b => ?_⟩
  · have h := ((hψ.mapL (tensorOp ((RA hc x).eff a) ((RB hc y).eff b))).mapL (innerSL ℂ ψ))
    have := h.mapL Complex.reCLM
    refine this.congr_fun fun j => ?_
    simp only [map_smul, smul_eq_mul, innerSL_apply_apply, Complex.reCLM_apply,
      Complex.re_ofReal_mul]
  · have h := (hψ.mapL (innerSL ℂ (tensorOp ((RA hc x).eff a) ((RB hc y).eff b) (dv j)))).mapL
      Complex.reCLM
    have e : (⟪ψ, tensorOp ((RA hc x).eff a) ((RB hc y).eff b) (dv j)⟫_ℂ).re =
        (⟪tensorOp ((RA hc x).eff a) ((RB hc y).eff b) (dv j), ψ⟫_ℂ).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    change HasSum _ (⟪ψ, tensorOp ((RA hc x).eff a) ((RB hc y).eff b) (dv j)⟫_ℂ).re
    rw [e]
    refine h.congr_fun fun i => ?_
    have e2 : (⟪tensorOp ((RA hc x).eff a) ((RB hc y).eff b) (dv j), dv i⟫_ℂ).re =
        (⟪dv i, tensorOp ((RA hc x).eff a) ((RB hc y).eff b) (dv j)⟫_ℂ).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    simp only [map_smul, smul_eq_mul, innerSL_apply_apply, Complex.reCLM_apply,
      Complex.re_ofReal_mul, e2]
    rw [dv, dv, pure_apply, pure_inner, Rd.inner_eff, Rd.inner_eff, ← Complex.ofReal_mul,
      Complex.ofReal_re]

/-! ### Finite windows -/

/-- The compression of a two-outcome measurement to a finite window. -/
def Rd.povm (r : Rd) (W : Finset ℤ) : POVM Bool W where
  E a := Matrix.of fun i j : W => (r.effEnt a i j : ℂ)
  posSemidef a := by
    have : (Matrix.of fun i j : W => (r.effEnt a i j : ℂ)) =
        Matrix.gram ℂ fun i : W => r.eff a (bv i) := by
      ext i j
      rw [Matrix.gram_apply, inner_sa (r.eff_sa a), ← ContinuousLinearMap.mul_apply, r.eff_mul,
        r.inner_eff]
      rfl
    rw [this]
    exact Matrix.posSemidef_gram _ _
  sum_eq_one := by
    ext i j
    simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.of_apply, Rd.effEnt, Matrix.one_apply,
      if_true, Bool.false_eq_true, if_false, Subtype.ext_iff]
    split_ifs <;> push_cast <;> ring

theorem chain_finite {l : ℤ → ℝ} (hc : Lab c) (W : Finset ℤ) (hW : ∀ i ∉ W, l i = 0)
    (hN : N l = 1) : ∃ S : QStrategy (Fin 3) (Fin 3) Bool Bool W W, bell S.corr = Q c l := by
  have hl : Sq l := summable_of_ne_finset_zero (s := W) fun i hi => by simp [hW i hi]
  have hN' : ∑ i : W, l i ^ 2 = 1 := by
    rw [← hN, N, tsum_eq_sum (s := W) fun i hi => by simp [hW i hi]]
    exact Finset.sum_coe_sort W fun i => l i ^ 2
  let S : QStrategy (Fin 3) (Fin 3) Bool Bool W W :=
    { ψ := fun u => if u.1 = u.2 then (l u.1 : ℂ) else 0
      norm_ψ := by
        simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, apply_ite star, star_zero,
          ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [← Complex.ofReal_one, ← hN', Complex.ofReal_sum]
        refine sum_congr rfl fun i _ => ?_
        simp [sq]
      alice := fun x => (RA hc x).povm W
      bob := fun y => (RB hc y).povm W }
  refine ⟨S, bell_core hc hl
    (g := fun j x y a b => ∑ i : W, l i * ((RA hc x).effEnt a i j * (RB hc y).effEnt b i j))
    (fun x y a b => ?_) fun j x y a b => ?_⟩
  · have e : S.corr x y a b = ∑ j ∈ W, l j * ∑ i : W, l i *
        ((RA hc x).effEnt a i j * (RB hc y).effEnt b i j) := by
      rw [← Finset.sum_coe_sort W]
      simp only [mul_sum]
      rw [sum_comm]
      change (star S.ψ ⬝ᵥ (((S.alice x).E a ⊗ₖ (S.bob y).E b).mulVec S.ψ)).re = _
      simp only [S, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply,
        apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Matrix.kroneckerMap_apply, Rd.povm, Matrix.of_apply]
      rw [Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, Complex.re_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [RCLike.star_def, Complex.conj_ofReal]
      norm_cast
      ring
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun j hj => by rw [hW j hj, zero_mul]
  · change HasSum _ (∑ i : W, _)
    rw [Finset.sum_coe_sort W fun i => l i * ((RA hc x).effEnt a i j * (RB hc y).effEnt b i j)]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by rw [hW i hi, zero_mul]

end

end MIPStar.I3322
