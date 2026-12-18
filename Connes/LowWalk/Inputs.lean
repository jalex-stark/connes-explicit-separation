module

public import Connes.Inset.Return
public import Connes.ThermalPotential

@[expose] public section
/-! The only smoother data needed for the auxiliary orbit walk. -/
namespace MIPStar.Connes.LowWalk

open Crown ThomGame.Analysis Weighted
noncomputable section
variable {d : ℕ} {δ β : ℝ}

theorem push_bound (hd : 128*δ ≤ β) :
    16*(5*β) + 128*δ ≤ 81*β := by
  linarith only [hd]

theorem six {B : Six d} (g : B.Strong δ) (hd : 128*δ ≤ β)
    (h : Thermal.Ready B.H β) (v : Thermal.Ready B.G β) :
    WordPush.Inputs B.H B.G β := by
  refine ⟨h,v,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  intro X hx e j i
  have small : B.Small X (5*β) := e
  exact (small.propagate g hx j i).trans (push_bound hd)

theorem base {B : Base d} (g : B.Inputs δ) (hd : 128*δ ≤ β)
    (h : Thermal.Ready B.H β) (v : Thermal.Ready B.G β) :
    WordPush.Inputs B.H B.G β := by
  refine ⟨h,v,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  intro X hx e j i
  have small : B.Small X (5*β) := e
  exact (small.propagate g hx j i).trans (push_bound hd)

end
end MIPStar.Connes.LowWalk
