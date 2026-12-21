import Connes.Phase3Wing.Project
import Connes.Phase3Wing.Layer
import Connes.Phase3Gap.Six
import Connes.SaberSeal
import Connes.Braid.FrameCycles
import Connes.Twine.FrameCycles

/-! Apply the reconstructed raw strategy before the Twine reading.
The input may come from the original rectangle or a routed game. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Crown Pack Prism
noncomputable section
variable {d k l w n m a h b j r i t u : ℕ} {δ η : ℝ}
  {Q : Clip.Bits w k} {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

def Refutes (s : Scheme l w) (a : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {X : Fin l → Obs d} {Q : Clip.Bits w k},
    size T = 1 → Actual s T X Q (tiny a) → False

theorem small_bound {s : Pack.Layout h w} (z : Refutes s a)
    (hw : (sheet s).pairs.length ≤ 2^j) :
    (rect s).qValue ≤ 1 - tiny (a*2+j) := by
  apply (sheet s).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨l,k,T,P,Q,ht,e⟩ := rectangle ((rectRead s).simulate S)
  apply z (X:=P) (Q:=Q) ht
  intro q m i t bad
  apply to_amplitude (w:=j) (rectHSNorm_nonneg _ _)
  apply (e _ _ i t).le.trans
  apply ((rectRead s).event S m bad).trans
  refine mul_le_mul ?_ (sub_le_comm.mp h.le)
    (sub_nonneg.mpr ((sheet s).played.winProb_le_one S.corr_isProb)) (by positivity)
  exact_mod_cast hw

#print axioms small_bound
end
end MIPStar.Connes.Phase3Wing
