import Connes.Dinur.BridgePath.Extension

/-! Normalisation of both full-cube chords on the extracted state. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {L R J U V A B ι κ : Type} [Fintype ι]

def normalizeVec (v : ι → ℂ) : ι → ℂ := (Real.sqrt (BridgeJoin.sq v))⁻¹ • v

theorem sq_smul (r : ℝ) (v : ι → ℂ) :
    BridgeJoin.sq (r • v) = r^2 * BridgeJoin.sq v := by
  rw [sq_norm, WithLp.toLp_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_norm]

theorem sq_normalize {v : ι → ℂ} (hp : 0 < BridgeJoin.sq v) :
    BridgeJoin.sq (normalizeVec v) = 1 := by
  rw [normalizeVec, sq_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]
  [Fintype U] [AddGroup U] [AddGroup V]

theorem Board.cube_smul (S : Board L A B ι κ) (C : Grid L U V A B) (H : Twist U)
    (x : ι × κ → ℂ) (r : ℝ) :
    S.cubeMean C H (r • x) unif = r^2 * S.cubeMean C H x unif := by
  simp only [cubeMean, endpoint, Matrix.mulVec_smul, chord_sq, ← smul_sub, sq_smul,
    Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem Board.cube_normalize (S : Board L A B ι κ) (C : Grid L U V A B) (H : Twist U)
    (x : ι × κ → ℂ) :
    S.cubeMean C H (normalizeVec x) unif =
      S.cubeMean C H x unif / BridgeJoin.sq x := by
  rw [normalizeVec, S.cube_smul, inv_pow, Real.sq_sqrt (sq_nonnegative _),
    div_eq_mul_inv, mul_comm]

theorem Source.beta_lt_one (J : Type) [Fintype J] [Nonempty J] {d : ℕ} (hd : 0 < d) :
    Source.beta J d < 1 := by
  have hj : 0 < Fintype.card J := Fintype.card_pos
  unfold Source.beta
  exact max_lt (by norm_num) (sub_lt_self _ (by positivity))

private theorem normalize_bound {x P b c : ℝ}
    (hp : 0 < P) (hq : P ≤ 1) (hb : b < 1)
    (h : (1-b)*x ≤ (c * Real.sqrt (1-P))^2) :
    x/P ≤ c^2 * ((1-P) / (P*(1-b))) := by
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hq)] at h
  rw [← mul_div_assoc, ← div_div]
  apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
  rw [div_mul_eq_mul_div, mul_comm x]
  exact div_le_div_of_nonneg_right h hp.le

variable [Fintype L] [Fintype R] [Fintype J] [Nonempty J] [Fintype V]
  {ν : Law L R} {D : Source J U} {H : Twist U} {C : Grid L U V A B}
  {S : Board L A B ι κ} {T : Tests L A B} {d : ℕ}
  {x : ι × κ → ℂ} {y : L → ι × κ → ℂ} {P a e₂ e₃ m₂ m₃ : ℝ}

/-- Both mean squared chord estimates on the same unit vector at P>0.
The β constant is calculated from the support count of the mask list. -/
theorem Geometry.normalized_paths (G : Geometry ν D H V)
    (hp : 0 < P) (hq : P ≤ 1) (hx : BridgeJoin.sq x = P)
    (hd : 0 < d) (good : D.Good d) (pass : Agrees (G.sample C) T)
    (cost : Costs S x y T (a * Real.sqrt (1-P))
      (e₂ * Real.sqrt (1-P)) (e₃ * Real.sqrt (1-P))
      (m₂ * Real.sqrt (1-P)) (m₃ * Real.sqrt (1-P))) :
    BridgeJoin.sq (normalizeVec x) = 1 ∧
      S.cubeMean C H (normalizeVec x) unif ≤
        chordPrice a e₂ e₃ m₂ m₃ ^ 2 * ((1-P) / (P * (1-Source.beta J d))) ∧
      S.swap.cubeMean C.swap H (normalizeVec x) unif ≤
        chordPrice a e₂ e₃ m₂ m₃ ^ 2 * ((1-P) / (P * (1-Source.beta J d))) := by
  have bounds := G.uniform_paths good pass cost
  rw [chordPrice_scale] at bounds
  rw [S.cube_normalize, S.swap.cube_normalize, hx]
  exact ⟨sq_normalize (hx.symm ▸ hp), normalize_bound hp hq (Source.beta_lt_one J hd) bounds.1,
    normalize_bound hp hq (Source.beta_lt_one J hd) bounds.2⟩

#print axioms Geometry.normalized_paths
end MIPStar.Connes.Dinur.BridgePath
