import Connes.Phase3Small.BeamOld
import Connes.ClipTurn

/-! A conditional row can also remain on the left. Its two old columns
carry the two bits. A full left representative of each bit gives the
commutator estimate needed for the balanced reconstruction. -/
namespace MIPStar.Connes.Phase3Small.Fletch
open Square Matrix AltPort
noncomputable section

variable {d k : ℕ} {T : Rect d k} {e f g h : ℝ}
    {P Q R S : M d} {A B : M k}

theorem flip (s : IsStarProjection S) (r : IsStarProjection R) (b : IsStarProjection B)
    (w : Square.Close h (S*(R*T)) (R*T*B)) :
    Square.Close h (B*(Tᴴ*R)) (Tᴴ*R*S) := by
  rw [Square.Close,size,← rectHSNorm_conjTranspose,conjTranspose_sub,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,r.isSelfAdjoint.isHermitian.eq,
    s.isSelfAdjoint.isHermitian.eq,b.isSelfAdjoint.isHermitian.eq]
  exact w.symm

#print axioms flip
end
end MIPStar.Connes.Phase3Small.Fletch
