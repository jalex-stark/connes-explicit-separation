import Connes.Dinur.BridgePath.Walk

/-! A finite weighted RMS triangle inequality, including zero weights. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

def rms (w f : Ω → ℝ) : ℝ := Real.sqrt (∑ o, w o * (f o)^2)

theorem rms_nonneg (w f : Ω → ℝ) : 0 ≤ rms w f := Real.sqrt_nonneg _

theorem rms_sq (hw : ∀ o, 0 ≤ w o) (f : Ω → ℝ) :
    rms w f ^ 2 = ∑ o, w o * (f o)^2 :=
  Real.sq_sqrt (sum_nonneg fun o _ => mul_nonneg (hw o) (sq_nonneg _))

private def weighted (w f : Ω → ℝ) : EuclideanSpace ℝ Ω :=
  WithLp.toLp 2 fun o => Real.sqrt (w o) * f o

private theorem rms_norm (hw : ∀ o, 0 ≤ w o) (f : Ω → ℝ) :
    rms w f = ‖weighted w f‖ := by
  rw [rms, EuclideanSpace.norm_eq]
  congr 1
  refine sum_congr rfl fun o _ => ?_
  change w o * f o ^ 2 = ‖Real.sqrt (w o) * f o‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw o)]

theorem rms_add (hw : ∀ o, 0 ≤ w o) (f g : Ω → ℝ) :
    rms w (fun o => f o + g o) ≤ rms w f + rms w g := by
  have h : weighted w (fun o => f o + g o) = weighted w f + weighted w g := by
    ext o
    change Real.sqrt (w o) * (f o + g o) = Real.sqrt (w o) * f o + Real.sqrt (w o) * g o
    rw [mul_add]
  rw [rms_norm hw, rms_norm hw, rms_norm hw, h]
  exact norm_add_le _ _

theorem rms_mono (hw : ∀ o, 0 ≤ w o) {f g : Ω → ℝ}
    (hf : ∀ o, 0 ≤ f o) (hfg : ∀ o, f o ≤ g o) : rms w f ≤ rms w g :=
  Real.sqrt_le_sqrt (sum_le_sum fun o _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf o) (hfg o) 2) (hw o))

theorem rms_const (hw : ∑ o, w o = 1) (c : ℝ) (hc : 0 ≤ c) :
    rms w (fun _ => c) = c := by
  rw [rms, ← Finset.sum_mul, hw, one_mul, Real.sqrt_sq hc]

theorem rms_bill (hw : ∀ o, 0 ≤ w o) (m b h g i e f c : Ω → ℝ) :
    rms w (fun o => bill (m o) (b o) (h o) (g o) (i o) (e o) (f o) (c o)) ≤
      bill (rms w m) (rms w b) (rms w h) (rms w g) (rms w i) (rms w e)
        (rms w f) (rms w c) := by
  unfold bill
  refine (rms_add hw _ _).trans (add_le_add le_rfl ?_)
  refine (rms_add hw _ _).trans (add_le_add le_rfl ?_)
  refine (rms_add hw _ _).trans (add_le_add le_rfl ?_)
  refine (rms_add hw _ _).trans (add_le_add le_rfl ?_)
  refine (rms_add hw _ _).trans (add_le_add le_rfl ?_)
  refine (rms_add hw _ _).trans (add_le_add le_rfl ?_)
  refine (rms_add hw _ _).trans (add_le_add le_rfl ?_)
  exact rms_add hw _ _

theorem bill_mono {m b h g i e f c m' b' h' g' i' e' f' c' : ℝ}
    (hm : m ≤ m') (hb : b ≤ b') (hh : h ≤ h') (hg : g ≤ g') (hi : i ≤ i')
    (he : e ≤ e') (hf : f ≤ f') (hc : c ≤ c') :
    bill m b h g i e f c ≤ bill m' b' h' g' i' e' f' c' :=
  add_le_add hb (add_le_add hm (add_le_add hh (add_le_add hg (add_le_add hi
    (add_le_add hm (add_le_add he (add_le_add hf hc)))))))

#print axioms rms_bill
end MIPStar.Connes.Dinur.BridgePath
