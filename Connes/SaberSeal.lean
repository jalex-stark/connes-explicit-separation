module

public import Connes.SaberPerfect
public import Connes.BlockBias.SaberExact
public import Connes.SaberCycles
public import Connes.BlockBias.SaberRead
public import Connes.Weft.Derive

@[expose] public section
/-! SPOOL §1. Read the state on the recovered sector and allow
relocation of rows that use only two bits. -/
namespace MIPStar.Connes.Saber
open Square Weft Crown

theorem canRead :
    BlockBias.Reading table (64*(((4294967296:ℕ):ℝ)*((32768:ℕ):ℝ))) := by
  refine BlockBias.Saber.reading ?_ (by norm_num)
  intro d k T ε s
  exact ⟨_,_,mirror_all s,small s⟩

theorem forces_of_reading {n m l t : ℕ} {s : Layout n l t} {c : Board n m}
    (g : s.Valid c) {b : ℕ} {C : ℝ} (p : BlockBias.Reading c C) (h : C ≤ 2^b) :
    Forces (s.board c) (b+6) := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := restore g u ht
  apply BlockBias.read_at q p h w
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms canRead
#print axioms forces_of_reading
end MIPStar.Connes.Saber
