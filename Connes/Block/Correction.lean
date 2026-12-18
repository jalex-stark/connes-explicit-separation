module

public import Connes.Block.Polar

@[expose] public section
/-! A finite averaging argument for the center and the commutant, NORMALIZATION.md §6.
The unique least-norm center of a family of closed balls is invariant under conjugation.
The group of algebra unitaries acts on every ball in the family by permuting its centers. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

theorem unit_ext (A : Alg d) (f g : M d →ₗ[ℝ] M d)
    (h : ∀ u ∈ unitsOf A, f u = g u) {x : M d} (hx : x ∈ A) : f x = g x := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, map_zero]
  have hh : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  obtain ⟨u, hu, v, hv, e⟩ := two_unitaries A (mem_smul hx _) hh
  apply smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr h0))
  apply smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • (‖x‖⁻¹ • f x) = (2 : ℝ) • (‖x‖⁻¹ • g x)
  rw [← map_smul f, ← map_smul g, two_smul ℝ, two_smul ℝ, ← map_add, ← map_add,
    ← e, map_add, map_add, h u hu, h v hv]

theorem units_one (A : Alg d) : (1 : M d) ∈ unitsOf A :=
  ⟨A.one_mem, (unitary (M d)).one_mem⟩

theorem units_mul {A : Alg d} {u v : M d} (hu : u ∈ unitsOf A) (hv : v ∈ unitsOf A) :
    u*v ∈ unitsOf A := ⟨A.mul_mem hu.1 hv.1, mul_mem hu.2 hv.2⟩

theorem units_adj {A : Alg d} {u : M d} (hu : u ∈ unitsOf A) : uᴴ ∈ unitsOf A :=
  ⟨mem_adj hu.1,unit_adj hu.2⟩

theorem q_mid (x y : M d) :
    q ((1/2 : ℝ) • (x+y)) = (q x + q y)/2 - q (x-y)/4 := by
  rw [q_smul, q_expand, ← ip, ← ip_self (x+y), ip_add, ip_comm (x+y),
    ip_add, ip_comm (x+y), ip_add, ip_comm y x, ip_self, ip_self]
  ring

theorem q_mid_le (x y z : M d) {r : ℝ} (h : q (x-z) ≤ r) (k : q (y-z) ≤ r) :
    q ((1/2 : ℝ) • (x+y) - z) ≤ r := by
  have e : (1/2 : ℝ) • (x+y) - z = (1/2 : ℝ) • ((x-z)+(y-z)) := by module
  rw [e, q_mid]
  linarith only [h,k,q_pos (x-z-(y-z))]

theorem hmid (x y : M d) {r : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) :
    ‖(1/2 : ℝ) • (x + y)‖ ≤ r := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  linarith only [norm_add_le x y,h,k]

theorem uconj_q {u : M d} (hu : u ∈ unitary (M d)) (x : M d) :
    q (u * x * uᴴ) = q x := by
  rw [q_unit_right (unit_adj hu), q_unit_left hu]

theorem uconj_q_sub {u : M d} (hu : u ∈ unitary (M d)) (x y : M d) :
    q (u * x * uᴴ - y) = q (x - uᴴ * y * u) := by
  rw [← uconj_q hu (x - uᴴ * y * u), mul_sub, sub_mul,
    ← Matrix.mul_assoc u (uᴴ * y), ← Matrix.mul_assoc u uᴴ, unit_R hu, one_mul,
    Matrix.mul_assoc y, unit_R hu, mul_one]

theorem uconj_bracket {u : M d} (hu : u ∈ unitary (M d)) (x : M d) :
    q (x - u * x * uᴴ) = q (bracket x u) := by
  rw [← q_unit_right hu (x - _), sub_mul, Matrix.mul_assoc (u * x), unit_L hu, mul_one]
  rfl

theorem bracket_flip (x y : M d) : q (bracket x y) = q (bracket y x) := q_symm _ _

variable [NeZero d]

/-- Average by minimizing the 2-norm among simultaneous approximants to all translates.
For center approximation take T = B, for commutant approximation take T = ⊤. -/
theorem average (B T : Alg d) (hBT : B ≤ T) {x : M d} (hx : x ∈ T) (hn : ‖x‖ ≤ 1)
    {r : ℝ} (hb : ∀ u ∈ unitsOf B, q (bracket x u) ≤ r) :
    ∃ z ∈ T, (∀ b ∈ B, z*b = b*z) ∧ q (x-z) ≤ r := by
  let S := {z : M d | (z ∈ T ∧ ‖z‖ ≤ 1) ∧ ∀ u ∈ unitsOf B, q (z-u*x*uᴴ) ≤ r}
  have hxS : x ∈ S := by
    refine ⟨⟨hx,hn⟩, fun u hu => ?_⟩
    rw [uconj_bracket hu.2]
    exact hb u hu
  have hc : IsCompact S := by
    have h : IsClosed {z : M d | ∀ u ∈ unitsOf B, q (z-u*x*uᴴ) ≤ r} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_le (continuous_q.comp (continuous_id.sub continuous_const)) continuous_const
    apply (isCompact_closedBall (0 : M d) 1).of_isClosed_subset
      (((alg_closed T).inter (isClosed_le continuous_norm continuous_const)).inter h)
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using! hz.1.2
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨x,hxS⟩ continuous_q.continuousOn
  refine ⟨z,hz.1.1,?_,?_⟩
  · intro b hb'
    refine unit_ext B (LinearMap.mulLeft ℝ z) (LinearMap.mulRight ℝ z) ?_ hb'
    intro u hu
    let y := u*z*uᴴ
    have hy : y ∈ S := by
      refine ⟨⟨T.mul_mem (T.mul_mem (hBT hu.1) hz.1.1) (hBT (mem_adj hu.1)),
        hmul (hmul (unit_norm hu.2) hz.1.2) (hadj (unit_norm hu.2))⟩, ?_⟩
      intro v hv
      rw [show y = u*z*uᴴ from rfl, uconj_q_sub hu.2]
      have h' := hz.2 _ (units_mul (units_adj hu) hv)
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h'
    have hm : (1/2 : ℝ) • (z+y) ∈ S :=
      ⟨⟨mem_smul (T.add_mem hz.1.1 hy.1.1) _, hmid z y hz.1.2 hy.1.2⟩,
        fun v hv => q_mid_le z y _ (hz.2 _ hv) (hy.2 _ hv)⟩
    have hq : q z ≤ q ((1/2 : ℝ) • (z+y)) := hmin hm
    have he : q y = q z := uconj_q hu.2 z
    rw [q_mid, he] at hq
    have hzy : z = y := sub_eq_zero.mp ((q_eq_zero _).mp
      (le_antisymm (by linarith only [hq]) (q_pos _)))
    have k := congrArg (· * u) hzy
    change z*u = u*z
    simpa only [y, Matrix.mul_assoc, unit_L hu.2, mul_one] using k
  · rw [q_symm]
    simpa only [one_mul, conjTranspose_one, mul_one] using hz.2 1 (units_one B)

/-- NORMALIZATION.md §6.3, the coordinate correction into a relative commutant. -/
theorem correct : Correction := by
  intro d _ B x e he hb
  obtain ⟨y,_,hy,hq⟩ := average B ⊤ le_top (x := x.val) (by trivial)
    (unit_norm x.prop) (r := e^2) (fun u hu => hb ⟨u,hu.2⟩ hu.1)
  let C := StarSubalgebra.centralizer ℂ (B : Set (M d))
  have hC : y ∈ C := by
    rw [StarSubalgebra.mem_centralizer_iff]
    exact fun b h => ⟨(hy b h).symm,(hy _ (B.star_mem' h)).symm⟩
  obtain ⟨v,hv,hk⟩ := polar_best C hC x
  refine ⟨⟨v,hv.2⟩,fun b h => ?_,?_⟩
  · exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp hv.1 b h).1).symm
  · rw [q_symm y x.val] at hk
    rw [two_mul]
    exact q_triangle he he hq (hk.trans hq)

#print axioms average
#print axioms correct

end
end MIPStar.Connes.Block
