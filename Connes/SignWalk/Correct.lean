module

public import Connes.Block.Correction
public import Connes.WordPush.Correct

@[expose] public section
/-!
# Affine averaging for a unitary correction

The compact midpoint argument in Block.Correction applies to an
affine upper bound on squared displacement. Apply it to the residual
of the expectation on the commutant. The averaged residual pairs to
zero against that residual, giving half the squared cost. Pythagoras
then absorbs the other half in the polar step.
-/
namespace MIPStar.Connes.SignWalk

open Matrix Microstate ConnesALT ConnesRound Block ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d]

theorem affine (B : Alg d) (x : M d) {r : ℝ}
    (hb : ∀ u ∈ unitsOf B, q (bracket x u) ≤ r) :
    ∃ z : M d, (∀ b ∈ B, z*b = b*z) ∧ q (z-x) ≤ q z - q x + r := by
  let S := {z : M d | ‖z‖ ≤ ‖x‖ ∧ ∀ u ∈ unitsOf B, q (z-u*x*uᴴ) ≤ q z - q x + r}
  have hxS : x ∈ S := by
    refine ⟨le_rfl, fun u hu => ?_⟩
    rw [uconj_bracket hu.2, sub_self,zero_add]
    exact hb u hu
  have hc : IsCompact S := by
    have h : IsClosed {z : M d | ∀ u ∈ unitsOf B, q (z-u*x*uᴴ) ≤ q z - q x + r} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_le (continuous_q.comp (continuous_id.sub continuous_const))
          ((continuous_q.sub continuous_const).add continuous_const)
    apply (isCompact_closedBall (0 : M d) ‖x‖).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter h)
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using! hz.1
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨x,hxS⟩ continuous_q.continuousOn
  refine ⟨z,?_,?_⟩
  · intro b hb'
    refine unit_ext B (LinearMap.mulLeft ℝ z) (LinearMap.mulRight ℝ z) ?_ hb'
    intro u hu
    let y := u*z*uᴴ
    have hy : y ∈ S := by
      refine ⟨?_,?_⟩
      · have hl := (norm_mul_le u z).trans (mul_le_of_le_one_left (norm_nonneg z)
          (unit_norm hu.2))
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          (hadj (unit_norm hu.2))).trans (hl.trans hz.1))
      intro v hv
      rw [show y = u*z*uᴴ from rfl, uconj_q_sub hu.2, uconj_q hu.2]
      have h' := hz.2 _ (units_mul (units_adj hu) hv)
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h'
    have hm : (1/2 : ℝ) • (z+y) ∈ S := by
      refine ⟨hmid z y hz.1 hy.1, fun v hv => ?_⟩
      have eq : (1/2 : ℝ) • (z+y) - v*x*vᴴ =
          (1/2 : ℝ) • ((z-v*x*vᴴ)+(y-v*x*vᴴ)) := by module
      rw [eq,q_mid,sub_sub_sub_cancel_right,q_mid]
      linarith only [hz.2 _ hv,hy.2 _ hv]
    have hq : q z ≤ q ((1/2 : ℝ) • (z+y)) := hmin hm
    have he : q y = q z := uconj_q hu.2 z
    rw [q_mid, he] at hq
    have hzy : z = y := sub_eq_zero.mp ((q_eq_zero _).mp
      (le_antisymm (by linarith only [hq]) (q_pos _)))
    have k := congrArg (· * u) hzy
    change z*u = u*z
    simpa only [y, Matrix.mul_assoc, unit_L hu.2, mul_one] using k
  · simpa only [one_mul, conjTranspose_one, mul_one] using hz.2 1 (units_one B)

theorem polar (B : Alg d) (x : UnitaryMatrix d) {r : ℝ}
    (hb : ∀ u ∈ unitsOf B, q (bracket x.val u) ≤ r) :
    ∃ v : UnitaryMatrix d, (∀ Z ∈ B, v.val * Z = Z * v.val) ∧ q (x.val - v.val) ≤ r := by
  let C := StarSubalgebra.centralizer ℂ (B : Set (M d))
  have h : ∀ u ∈ unitsOf B, q (bracket (x.val - E C x.val) u) ≤ r := by
    intro u hu
    have he := ((StarSubalgebra.mem_centralizer_iff ℂ).mp (E_mem C x.val) u hu.1).1
    rw [bracket,sub_mul,mul_sub,he,sub_sub_sub_cancel_right]
    exact hb _ hu
  obtain ⟨y,hy,hq⟩ := affine B _ h
  have hC : y ∈ C := by
    rw [StarSubalgebra.mem_centralizer_iff]
    exact fun b h => ⟨(hy b h).symm,(hy _ (B.star_mem' h)).symm⟩
  rw [q_expand,← Block.ip,ip_sub,E_pair _ hC,sub_self] at hq
  obtain ⟨v,hv,hk⟩ := polar_best C (E_mem C x.val) x
  refine ⟨⟨v,hv.2⟩,fun b h => ?_,?_⟩
  · exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp hv.1 b h).1).symm
  · change q (x.val - v) ≤ r
    rw [q_symm, q_expand,← Block.ip,← E_pair C hv.1]
    rw [q_symm _ x.val,q_symm _ v,q_expand,← Block.ip] at hk
    rw [E_pyth] at hq hk
    linarith only [hq,hk]

open WordPush (word word_bound Inputs)
variable {β : ℝ} {H : Fin 5 → UnitaryMatrix d} {G : Fin 9 → UnitaryMatrix d}
variable {p : Terminal.Profile} {B : StarSubalgebra ℂ (CMatrix d)}

theorem correct (hp : Direct.Admissible p) (t : Inputs H G β)
    (b : Terminal.Regular p G B) (w : List (Fin 9)) :
    ∃ v : UnitaryMatrix d, (∀ Z ∈ B, v.val * Z = Z * v.val) ∧
      Crown.Near (512*p.energy + (2+6*w.length)*β) (word G w) v := by
  have := hp.energy
  have := t.nonneg
  obtain ⟨v,hv,he⟩ := polar B (word G w)
    (r:=(512*p.energy + (2+6*w.length)*β)^2) (by
      intro x hx
      rw [sq_comm]
      exact pow_le_pow_left₀ (disp_pos _ _)
        (word_bound t.full b hx.1 (matrixOpNorm_unitary_le ⟨_,hx.2⟩) w) _)
  exact ⟨v,hv,Crown.Near.of_sq (by positivity) he⟩

end
end MIPStar.Connes.SignWalk
