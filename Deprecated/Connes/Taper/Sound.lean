import Deprecated.Connes.Prism.Sound

/-! The score estimate for an unpaired ternary layout, with signs
recovered in stages from conditional reports. -/
namespace MIPStar.Connes.Taper

open Matrix AltPort Square Trit Clip Crown Prism
noncomputable section
variable {l w a j : ℕ} {s : Scheme l w} {f : Plan l w}

theorem sound (z : Excludes s f a) (hw : (rules s).length ≤ 2^j) :
    (Clip.game s).qValue ≤ 1 - tiny (a*2+j) := by
  apply (spec s).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,T,P,Q,ht,e⟩ := rectangle S
  refine z (X := P) (Q := Q) ht (straight (tiny_pos _).le ?_)
  intro r v i t h₀
  obtain ⟨b,hb⟩ := Rule.fails (Equiv.refl _) (Equiv.refl _) (rules s) v h₀
  apply to_amplitude (w := j) (rectHSNorm_nonneg _ _)
  apply (e _ _ i t).le.trans
  apply ((spec s).event S.corr_isProb b hb).trans
  refine mul_le_mul ?_ (sub_le_comm.mp h.le)
    (sub_nonneg.mpr ((spec s).played.winProb_le_one S.corr_isProb)) (by positivity)
  exact_mod_cast (Rule.mass (Equiv.refl _) (Equiv.refl _) (rules s)).trans hw

#print axioms sound
end
end MIPStar.Connes.Taper
