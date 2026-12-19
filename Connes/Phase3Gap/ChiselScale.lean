import Connes.Phase3Gap.Chisel

/-! Pass the profile to the four different estimates on a single normalized state. -/
namespace MIPStar.Connes.Phase3Gap.Chisel
open AltPort Crown Weighted ConnesSeven FiveSharp Accel Square Crest Point Phase3Obstruction
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
variable {d k : ℕ} {B : Base d} {D : CMatrix d} {Z : Rect d k} {η ε δ β : ℝ}

variable {q : Fin 18 → ℕ} {J K W a r t y : ℕ}
    {C : Base k} {x z : ℝ}

theorem receive (n : 0 < size Z) (g : η ≤ size Z*δ) (p : 0 ≤ δ)
    (f : Claims q B (Bound Z η))
    (ma : Moves Z η a B.a C.a) (mr : Moves Z η r B.r C.r)
    (mt : Moves Z η t B.t C.t) (my : Moves Z η y B.y C.y)
    (xa : 142*(a:ℝ) ≤ 100*x) (xr : 142*(r:ℝ) ≤ 100*x)
    (xt : 142*(t:ℝ) ≤ 100*x) (zy : 142*(y:ℝ) ≤ 100*z)
    (xk : x ≤ K) (xj : x ≤ J) (zj : z ≤ J) (cap : 128*J ≤ W)
    (price : ∀ i, q i ≤ weightLimits i*J)
    (swing : ∀ i : Fin 4, q (![1,9,10,11] i) ≤ weightLimits (![1,9,10,11] i)*K)
    (bill : ∀ i, q i ≤ W)
    (carry : ∀ [NeZero d] (M : CMatrix d),
      Accel.Raw B M (J*δ) → Ledger.Shear B M (K*δ) → Ledger.Motion B M (x*δ) (z*δ) →
      Atlas.Fine B M (prices q δ) → Basic B M (W*δ) → IsSelfAdjoint M → hsNorm M = 1 → False) :
    False := by
  let c : ℂ := ((size Z)⁻¹ : ℝ)
  have hc : ‖c‖ = (size Z)⁻¹ := by
    rw [show c = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n)]
  have ht : size (c • Z) = 1 := by
    rw [show size (c • Z) = ‖c‖ * size Z from rectHSNorm_smul _ _ _,hc]
    exact inv_mul_cancel₀ n.ne'
  letI := Weighted.rows_ne ht
  let D := weight (c • Z)
  have s (i : ℕ) : ‖c‖ * ((i:ℝ)*η) ≤ i*δ := by
    rw [hc,inv_mul_le_iff₀ n]
    convert mul_le_mul_of_nonneg_left g (Nat.cast_nonneg i) using 1 <;> ring
  have w {i : ℕ} {u : ℝ} (b : 142*(i:ℝ) ≤ 100*u) :
      2*(71/100*(‖c‖ * ((i:ℝ)*η))) ≤ u*δ := by
    linarith only [s i,mul_le_mul_of_nonneg_right b p]
  have A : disp B.a D ≤ x*δ := Pilot.shift ma (w xa)
  have R : disp B.r D ≤ x*δ := Pilot.shift mr (w xr)
  have T : disp B.t D ≤ x*δ := Pilot.shift mt (w xt)
  have Y : disp B.y D ≤ z*δ := Pilot.shift my (w zy)
  have L : x*δ ≤ (J:ℝ)*δ := mul_le_mul_of_nonneg_right xj p
  have U : x*δ ≤ (K:ℝ)*δ := mul_le_mul_of_nonneg_right xk p
  have v : Claims q B (Rate D δ) := by
    apply f.pay
    intro i u v h
    change WeightedNear (weight (c • Z)) _ _ _
    rw [WeightedNear,weight_test,Matrix.sub_mul]
    exact ((show AtVec Z (i*η) u v from h).scale c).mono (s i)
  have a1 := A.trans L
  have a2 := R.trans L
  have a3 := T.trans L
  have a4 := Y.trans (mul_le_mul_of_nonneg_right zj p)
  have relation : 128*((J:ℝ)*δ) ≤ (W:ℝ)*δ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) p
  exact carry D (Point.input (broad p v price) a1 a2 a3 a4)
    (Pilot.shear (narrow p v swing) (R.trans U) (T.trans U)) ⟨A,R,T,Y⟩ (fine v)
    (basic (uniform p v bill) relation a1 a2 a3 a4) (weight_self _) (weight_unit _ ht)

#print axioms receive
end
end MIPStar.Connes.Phase3Gap.Chisel
