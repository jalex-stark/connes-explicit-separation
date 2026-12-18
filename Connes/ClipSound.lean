module

public import Connes.ClipBridge

@[expose] public section
/-! CLIP §4. An arbitrary finite strategy for the smaller scheme
would yield a forbidden rectangular witness. -/
namespace MIPStar.Connes.Clip

open Matrix Square ThomGame.Analysis Crown Trit
noncomputable section

variable {n m w l r b a j : ℕ} {C : ℝ} {s : Scheme l w} {c : Board n m}
  {p : Wire.Plan n w} {f : Fin w → Probe l} {u : Guide l w n m}

theorem from_loss {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QStrategy (Fin l) (Fin w) J K ι κ) (hw : (rules s).length ≤ 2^j)
    (h : 1-(spec s).played.winProb S.corr ≤ tiny (a*2+j)) :
    ∃ (d k : ℕ) (T : Rect d k) (Q : Bits w k) (X : Fin l → Obs d),
      size T = 1 ∧ Raw T Q X s (tiny a) := by
  obtain ⟨d,k,T,P,Q,ht,e⟩ := rectangle S
  refine ⟨d,k,T,Q,P,ht,read_raw ?_⟩
  intro r v i t h₀
  obtain ⟨z,hz⟩ := Rule.fails (Equiv.refl _) (Equiv.refl _) (rules s) v h₀
  apply to_amplitude (w := j) (rectHSNorm_nonneg _ _)
  apply (e _ _ i t).le.trans
  apply ((spec s).event S.corr_isProb z hz).trans
  refine mul_le_mul ?_ h (sub_nonneg.mpr ((spec s).played.winProb_le_one S.corr_isProb))
    (by positivity)
  exact_mod_cast (Rule.mass (Equiv.refl _) (Equiv.refl _) (rules s)).trans hw

def bits (r b j : ℕ) := (r+(b+13)+21)*2+j

theorem sound (v : supplied s f = true) (t : permits s u = true)
    (e : enough s u c p = true) (a : Wire.usable c = true)
    (hp : CanRead c C) (hc : C ≤ 2^b) (hw : (rules s).length ≤ 2^j) (g : ¬ Witness (tiny r)) :
    (game s).qValue ≤ 1 - tiny (bits r b j) := by
  apply (spec s).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,T,Q,X,ht,y⟩ := from_loss (a := r+(b+13)+21) S hw (sub_le_comm.mp h.le)
  obtain ⟨z⟩ := bridge (tiny_pos _).le y v t e
  obtain ⟨d',k',Z,hz,⟨q⟩⟩ := Wire.simulation z ht a
  apply g (at_precision q hp hc hz _)
  rw [← mul_assoc _ 640,← mul_assoc _ (3*640),← mul_assoc _ (25*(3*640))]
  exact (mul_le_mul_of_nonneg_right (show (32:ℝ)*(25*(3*640)) ≤ 2^21 by norm_num)
    (tiny_pos _).le).trans (tiny_mul (by omega))

#print axioms sound

end
end MIPStar.Connes.Clip
