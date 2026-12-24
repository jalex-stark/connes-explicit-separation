import Connes.I3322.Upper

/-!
# The value of commuting reflections

A symmetric partition of the spectrum turns the value of six reflections into the functional of
a table, up to an error that vanishes with the mesh.
-/

namespace MIPStar.I3322

open Finset

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `I₃₃₂₂` value in terms of `±1`-valued observables. -/
def val (ψ : H) (a b : Fin 3 → H →L[ℂ] H) : ℝ :=
  -1 + (Ex ψ (a 0) + Ex ψ (a 1)) / 4 - (Ex ψ (b 0) + Ex ψ (b 1)) / 4 +
    (Ex ψ (a 0 * b 0) + Ex ψ (a 0 * b 1) + Ex ψ (a 1 * b 0) + Ex ψ (a 1 * b 1)
      - Ex ψ (a 0 * b 2) + Ex ψ (a 1 * b 2) - Ex ψ (a 2 * b 0) + Ex ψ (a 2 * b 1)) / 4

/-- Two commuting triples of self-adjoint unitaries and a unit vector. -/
structure Refl (ψ : H) (a b : Fin 3 → H →L[ℂ] H) : Prop where
  unit : ‖ψ‖ = 1
  a_sa : ∀ x, IsSelfAdjoint (a x)
  b_sa : ∀ y, IsSelfAdjoint (b y)
  a_sq : ∀ x, a x * a x = 1
  b_sq : ∀ y, b y * b y = 1
  comm : ∀ x y, Commute (a x) (b y)

theorem norm_refl_le {a : H →L[ℂ] H} (h : IsSelfAdjoint a) (h2 : a * a = 1) : ‖a‖ ≤ 1 := by
  have e : ‖a‖ * ‖a‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h.star_eq, h2]; exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg a]

/-- Half the sum. -/
def zz (a : Fin 3 → H →L[ℂ] H) : H →L[ℂ] H := (1 / 2 : ℝ) • (a 0 + a 1)

/-- Half the difference. -/
def xx (a : Fin 3 → H →L[ℂ] H) : H →L[ℂ] H := (1 / 2 : ℝ) • (a 1 - a 0)

section

variable {a : Fin 3 → H →L[ℂ] H} (h : ∀ x, IsSelfAdjoint (a x)) (h2 : ∀ x, a x * a x = 1)

include h

theorem zz_sa : IsSelfAdjoint (zz a) :=
  IsSelfAdjoint.smul (IsSelfAdjoint.all _) ((h 0).add (h 1))

theorem xx_sa : IsSelfAdjoint (xx a) :=
  IsSelfAdjoint.smul (IsSelfAdjoint.all _) ((h 1).sub (h 0))

include h2

theorem zz_norm : ‖zz a‖ ≤ 1 := by
  have h0 := norm_refl_le (h 0) (h2 0)
  have h1 := norm_refl_le (h 1) (h2 1)
  rw [zz, norm_smul]
  have := norm_add_le (a 0) (a 1)
  norm_num
  linarith

omit [CompleteSpace H] h in
theorem xx_zz : xx a * zz a = -(zz a * xx a) := by
  simp only [xx, zz, smul_mul_smul_comm, mul_add, mul_sub, add_mul, sub_mul, h2, ← smul_neg]
  congr 1; abel

omit [CompleteSpace H] h in
theorem xx_xx : xx a * xx a = 1 - zz a * zz a := by
  simp only [xx, zz, smul_mul_smul_comm, mul_add, mul_sub, add_mul, sub_mul, h2]
  module

end

variable {ψ : H} {a b : Fin 3 → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem val_eq : val ψ a b = Ex ψ (zz a * zz b) + Ex ψ (zz a) / 2 - Ex ψ (zz b) / 2 - 1 +
    Ex ψ (xx a * b 2) / 2 + Ex ψ (a 2 * xx b) / 2 := by
  simp only [val, zz, xx, smul_mul_assoc, mul_smul_comm, mul_add, mul_sub,
    add_mul, sub_mul, Ex_smul, Ex_add, Ex_sub]
  ring

variable {T : Set ℝ} {ε : ℝ} {ι : Type} [Fintype ι] [LinearOrder ι]

set_option maxHeartbeats 1000000 in
/-- The value is at most the bound for monotone chains, up to the mesh of the partition. -/
theorem val_le_of_part [Nonempty ι] (R : Refl ψ a b) (P : Part T ε ι) (hTI : T ⊆ Set.Icc (-1) 1)
    (hε : 0 ≤ ε) (hA : spectrum ℝ (zz a) ⊆ T) (hB : spectrum ℝ (zz b) ⊆ T)
    {X : Set ℝ} (hX : X ⊆ Set.Icc (-1) 1) {m : ℝ} (hm : 1 / 4 ≤ m) (hBd : Bd (Cls X) m)
    (hxX : ∀ k, P.x k ∈ X) : val ψ a b ≤ m + 3 * ε + √(2 * ε) := by
  have sA := zz_sa R.a_sa
  have sB := zz_sa R.b_sa
  set F : ι → H →L[ℂ] H := fun k => cfc (P.f k) (zz a) with hF
  set G : ι → H →L[ℂ] H := fun k => cfc (P.f k) (zz b) with hG
  have Fsa (k : ι) : IsSelfAdjoint (F k) := cfc_predicate _ _
  have Gsa (k : ι) : IsSelfAdjoint (G k) := cfc_predicate _ _
  have cAB (x : Fin 3) : Commute (zz a) (b x) :=
    ((R.comm 0 x).add_left (R.comm 1 x)).smul_left _
  have cBA (x : Fin 3) : Commute (zz b) (a x) :=
    ((R.comm x 0).symm.add_left (R.comm x 1).symm).smul_left _
  have cZ : Commute (zz a) (zz b) := ((cAB 0).add_right (cAB 1)).smul_right _
  have cFG (k l : ι) : Commute (F k) (G l) :=
    (sB.commute_cfc (sA.commute_cfc cZ (P.f k)).symm (P.f l)).symm
  have tF := P.sum_op sA hA
  have tG := P.sum_op sB hB
  let θ : ι → ι → ℝ := fun k l => ‖F k (G l ψ)‖ ^ 2
  have θe (k l : ι) : θ k l = Ex ψ (F k * F k * (G l * G l)) := by
    have e : F k * F k * (G l * G l) = G l * (F k * F k) * G l := by
      rw [← mul_assoc, ← ((cFG k l).mul_left (cFG k l)).eq]
    rw [e, Ex, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, ← inner_sa (Gsa l), ← inner_sa (Fsa k)]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have rθ (k : ι) : ∑ l, θ k l = ‖F k ψ‖ ^ 2 := by
    simp only [θe]
    rw [← Ex_sum, ← mul_sum, tG, mul_one, Ex_mul_self ψ (Fsa k)]
  have cθ (l : ι) : ∑ k, θ k l = ‖G l ψ‖ ^ 2 := by
    simp only [θe]
    rw [← Ex_sum, ← sum_mul, tF, one_mul, Ex_mul_self ψ (Gsa l)]
  have totF : ∑ k, ‖F k ψ‖ ^ 2 = 1 := by
    have := congrArg (Ex ψ) tF
    rw [Ex_sum, Ex_one, R.unit, one_pow] at this
    rw [← this]
    exact sum_congr rfl fun k _ => (Ex_mul_self ψ (Fsa k)).symm
  have totθ : ∑ k, ∑ l, θ k l = 1 := by simp only [rθ, totF]
  -- the diagonal part
  set ZA := ∑ k, P.x k • (F k * F k) with hZA
  set ZB := ∑ k, P.x k • (G k * G k) with hZB
  have eA : ‖zz a - ZA‖ ≤ ε := P.norm_sub_le sA hA hε
  have eB : ‖zz b - ZB‖ ≤ ε := P.norm_sub_le sB hB hε
  have nB : ‖ZB‖ ≤ 1 := P.norm_le hB
  have nA : ‖zz a‖ ≤ 1 := zz_norm R.a_sa R.a_sq
  have E1 : Ex ψ (zz a * zz b) ≤ Ex ψ (ZA * ZB) + 2 * ε := by
    have h := (abs_le.1 (abs_Ex_le ψ R.unit (zz a * zz b - ZA * ZB))).2
    have e : zz a * zz b - ZA * ZB = zz a * (zz b - ZB) + (zz a - ZA) * ZB := by noncomm_ring
    have h' : ‖zz a * zz b - ZA * ZB‖ ≤ 2 * ε := by
      rw [e]
      calc _ ≤ ‖zz a‖ * ‖zz b - ZB‖ + ‖zz a - ZA‖ * ‖ZB‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 1 * ε + ε * 1 := by gcongr
        _ = _ := by ring
    rw [Ex_sub] at h; linarith
  have E2 : Ex ψ (zz a) ≤ Ex ψ ZA + ε := by
    have h := (abs_le.1 (abs_Ex_le ψ R.unit (zz a - ZA))).2
    rw [Ex_sub] at h; linarith
  have E3 : Ex ψ ZB ≤ Ex ψ (zz b) + ε := by
    have h := (abs_le.1 (abs_Ex_le ψ R.unit (zz b - ZB))).1
    rw [Ex_sub] at h; linarith
  have D1 : Ex ψ (ZA * ZB) = ∑ k, ∑ l, P.x k * P.x l * θ k l := by
    rw [hZA, hZB, sum_mul_sum, Ex_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Ex_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, Ex_smul, θe]
  have D2 : Ex ψ ZA = ∑ k, ∑ l, P.x k * θ k l := by
    rw [hZA, Ex_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Ex_smul, Ex_mul_self ψ (Fsa k), ← rθ, mul_sum]
  have D3 : Ex ψ ZB = ∑ k, ∑ l, P.x l * θ k l := by
    rw [sum_comm, hZB, Ex_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Ex_smul, Ex_mul_self ψ (Gsa k), ← cθ, mul_sum]
  have D : Ex ψ (ZA * ZB) + Ex ψ ZA / 2 - Ex ψ ZB / 2 - 1 =
      ∑ k, ∑ l, d (P.x k) (P.x l) * θ k l := by
    rw [D1, D2, D3]
    rw [← totθ]
    simp only [sum_div, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by unfold d; ring
  -- the coupling part
  have C1 := P.coupling sA hA hTI hε ψ R.unit (xx_sa R.a_sa) nA (xx_zz R.a_sq) (xx_xx R.a_sq)
    (norm_refl_le (R.b_sa 2) (R.b_sq 2)) (cAB 2)
    (((R.comm 1 2).sub_left (R.comm 0 2)).smul_left _)
  have cX : Commute (xx b) (a 2) :=
    ((R.comm 2 1).symm.sub_left (R.comm 2 0).symm).smul_left _
  have C2 := P.coupling sB hB hTI hε ψ R.unit (xx_sa R.b_sa) (zz_norm R.b_sa R.b_sq)
    (xx_zz R.b_sq) (xx_xx R.b_sq) (norm_refl_le (R.a_sa 2) (R.a_sq 2)) (cBA 2) cX
  rw [cX.eq] at C2
  -- symmetrise the table
  let θ' : ι → ι → ℝ := fun k l => (θ k l + θ (P.ν l) (P.ν k)) / 2
  let e : ι ≃ ι := Function.Involutive.toPerm P.ν P.invol
  have θ0 (k l : ι) : 0 ≤ θ k l := sq_nonneg _
  have tot' : ∑ k, ∑ l, θ' k l = 1 := by
    have h1 : ∑ k, ∑ l, θ (P.ν l) (P.ν k) = 1 := by
      rw [sum_comm, ← totθ, ← e.sum_comp fun k => ∑ l, θ k l]
      exact sum_congr rfl fun k _ => e.sum_comp fun l => θ (e k) l
    simp only [θ', ← sum_div, sum_add_distrib, h1, totθ]; norm_num
  have hΦ := Phi_le hX hm hBd P.strict hxX (θ := θ')
    (fun k l => by have := θ0 k l; have := θ0 (P.ν l) (P.ν k); positivity) tot'
  have D' : ∑ k, ∑ l, d (P.x k) (P.x l) * θ' k l = ∑ k, ∑ l, d (P.x k) (P.x l) * θ k l := by
    have h1 : ∑ k, ∑ l, d (P.x k) (P.x l) * θ (P.ν l) (P.ν k) =
        ∑ k, ∑ l, d (P.x k) (P.x l) * θ k l := by
      rw [sum_comm, ← e.sum_comp fun k => ∑ l, d (P.x k) (P.x l) * θ k l]
      refine sum_congr rfl fun k _ => ?_
      rw [← e.sum_comp fun l => d (P.x (e k)) (P.x l) * θ (e k) l]
      refine sum_congr rfl fun l _ => ?_
      change _ = d (P.x (P.ν k)) (P.x (P.ν l)) * θ (P.ν k) (P.ν l)
      rw [P.x_ν, P.x_ν, d_neg]
    have h2 : ∑ k, ∑ l, d (P.x k) (P.x l) * θ' k l =
        (∑ k, ∑ l, d (P.x k) (P.x l) * θ k l +
          ∑ k, ∑ l, d (P.x k) (P.x l) * θ (P.ν l) (P.ν k)) / 2 := by
      simp only [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by simp only [θ']; ring
    rw [h2, h1]; ring
  have rm (c : ι) : rowm θ' c = (‖F c ψ‖ ^ 2 + ‖G (P.ν c) ψ‖ ^ 2) / 2 := by
    rw [rowm, ← sum_div, sum_add_distrib, rθ, ← cθ]
    congr 2; exact e.sum_comp fun l => θ l (P.ν c)
  have cm (c : ι) : colm θ' c = (‖G c ψ‖ ^ 2 + ‖F (P.ν c) ψ‖ ^ 2) / 2 := by
    rw [colm, ← sum_div, sum_add_distrib, cθ, ← rθ]
    congr 2; exact e.sum_comp fun l => θ (P.ν c) l
  have cs (c : ι) : (‖F c ψ‖ * ‖F (P.ν c) ψ‖ + ‖G c ψ‖ * ‖G (P.ν c) ψ‖) / 2 ≤
      √(rowm θ' c * colm θ' c) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [rm, cm]
    nlinarith [sq_nonneg (‖F c ψ‖ * ‖G c ψ‖ - ‖F (P.ν c) ψ‖ * ‖G (P.ν c) ψ‖)]
  have C : (∑ k, s (P.x k) * (‖F k ψ‖ * ‖F (P.ν k) ψ‖)) / 2 +
      (∑ k, s (P.x k) * (‖G k ψ‖ * ‖G (P.ν k) ψ‖)) / 2 ≤
      ∑ c, s (P.x c) * √(rowm θ' c * colm θ' c) := by
    rw [sum_div, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (cs k) (s_nonneg (P.x k))
    exact le_trans (le_of_eq (by ring)) this
  rw [Phi, D', ← D] at hΦ
  rw [val_eq]
  linarith only [hΦ, C, C1, C2, E1, E2, E3]

end

end MIPStar.I3322
