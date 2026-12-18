module

public import Connes.CrestPrice

@[expose] public section
/-! A triangle may have an identity edge inserted as a fourth step.
The step still has a mirror on the original vector. -/
namespace MIPStar.Connes.Fuse

open Square Win
noncomputable section
variable {n m d k : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}

theorem identity_port (s : Trial c T ε) {x : Fin n} {i j : I} {z : J} {b : ℕ}
    (e : c.Edge x (c.Y z) i j false) (p : 104 ≤ b) :
    Crest.Port s ((b:ℝ)*ε) x i j false 2 1 := by
  have a := AtVec.symm (s.unit_path e p)
  have v := (s.first z i j).hit e p
  exact ⟨by simpa using a,_,v⟩

#print axioms identity_port

end
end MIPStar.Connes.Fuse
