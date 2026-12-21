import Connes.Phase3Wing.Block
import Deprecated.Connes.Phase3Wing.Reading

/-! Declarations formerly in `Connes.Phase3Wing.Block` that no main theorem uses. -/

/-! Apply the reconstructed raw strategy before the Twine reading.
The input may come from the original rectangle or a routed game. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Crown Pack Prism
noncomputable section
variable {d k l w n m a h b j r i t u : ℕ} {δ η : ℝ}
  {Q : Clip.Bits w k} {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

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

#print axioms forbids
end
end MIPStar.Connes.Phase3Wing
