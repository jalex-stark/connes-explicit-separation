import Connes.Phase3Wing.Project
import Connes.Phase3Wing.Reading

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

theorem forbids {s' : Scheme u w} {g : Fin w → Probe (l+u)}
    {z : Guide (l+u) w n m} {c : Board n m} {p : Wire.Plan n w}
    (path : Route s f i a) (e : complete f i = true) (v : Cross.Completes s s' t)
    (x : supplied (Fin.append s s') g = true) (y : permits (Fin.append s s') z = true)
    (b₁ : Clip.enough (Fin.append s s') z c p = true) (b₂ : Wire.usable c = true)
    (read : Reading c b) (deny : ¬ Witness (tiny r)) :
    Refutes s (r+b+21+Cross.width t+a) := by
  intro d k T P Q ht ε
  obtain ⟨Y,y₀⟩ := rebuild path e v (l₁:=r+b+21) ε
  obtain ⟨w⟩ := bridge (tiny_pos _).le y₀ x y b₁
  obtain ⟨d',k',Z,hz,⟨q⟩⟩ := Wire.simulation w ht b₂
  apply deny (read q hz _)
  rw [← mul_assoc _ 640,← mul_assoc _ (3*640),← mul_assoc _ (25*(3*640))]
  exact (mul_le_mul_of_nonneg_right (show (32:ℝ)*(25*(3*640)) ≤ 2^21 by norm_num)
    (tiny_pos _).le).trans (tiny_mul (by omega))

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

#print axioms forbids
#print axioms small_bound
end
end MIPStar.Connes.Phase3Wing
