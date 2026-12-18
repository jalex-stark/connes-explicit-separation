module

public import Connes.JointTest.Distance
public import Connes.CommonCut.Reserve
public import Connes.TallGap.Stacked
public import Connes.Pulse.Pair

@[expose] public section
/-! Strengthen the initial family while retaining the original obstruction. -/
namespace MIPStar.Connes.JointTest

open ThomGame.Analysis
open CommonCut (Reserve Schedule first obstruction)
open HalfStack (Stacked)
open Refine (Channel)

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {c : Channel U β}

def Repels (s : Aperture.Seed c n γ ν) : Prop :=
  ∀ i (X Y p : CMatrix d), IsStarProjection p →
    (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (s.Q i)).re →
    IsSelfAdjoint X → p*X = X → 0 ≤ Y → Y ≤ s.Q i → hsNorm Y ≤ hsNorm X →
    3/10 * hsNorm X^2 ≤ hsNorm (X-c.symm Y)^2 + 2^54 * matrixCoordinateEnergy U (c.symm Y)

variable [NeZero d] [NeZero h]

theorem seed (f : Pulse.Profile c) (q : Approved (Layered.dilute U) η ρ)
    (sched : Schedule γ β ν η ρ) :
    ∃ n, ∃ s : Aperture.Seed c n γ 3, Repels s ∧ Reserve s ν ρ := by
  obtain ⟨n,a,j⟩ := select (Layered.channel f) sched q
  let b := first a (Layered.channel f)
  have step (i : Fin n) (p Y : CMatrix d) (hp : IsStarProjection p) (hn : p ≠ 0)
      (ht : (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (b.Q i)).re)
      (hy : 0 ≤ Y) (hq : Y ≤ b.Q i) (hv : (normalizedTrace Y).re ≤ (normalizedTrace p).re)
      (ho : 21/32 * (normalizedTrace p).re ≤ (normalizedTrace (p*c.symm Y)).re) :
      (1/2:ℝ)^76*(normalizedTrace p).re < matrixCoordinateEnergy U (c.symm Y) := by
    have he := obstruction b i p Y hp hn ht hy hq hv ho
    rw [Layered.energy] at he
    change _ < matrixCoordinateEnergy U (c.symm Y)/16 at he
    linarith only [he]
  have term (i : Fin n) (X Y p : CMatrix d) (hp : IsStarProjection p)
      (hm : (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (b.Q i)).re)
      (hx : IsSelfAdjoint X) (hs : p*X = X)
      (hy : 0 ≤ Y) (hle : Y ≤ b.Q i) (hn : hsNorm Y ≤ hsNorm X) :
      3/10 * hsNorm X^2 ≤ hsNorm (X-c.symm Y)^2 +
        2^54 * matrixCoordinateEnergy U (c.symm Y) := by
    have hh := distance (h:=h) (U:=U) (sch:=sched) (n:=n) (a:=a) (c:=Layered.channel f)
      (X:=X) (Y:=Y) (p:=p) j b i hp hm hx hs hy hle hn
    change 3/10 * hsNorm X^2 ≤ hsNorm (X-c.symm Y)^2 +
      2^54 * matrixCoordinateEnergy U (c.symm Y) at hh
    exact hh
  refine ⟨n,⟨b.Q,b.projQ,b.total,b.row,b.variance,b.coverage,step⟩,term,?_⟩
  exact fun _ _ _ hm ht hq => b.after_cut hm ht hq

end MIPStar.Connes.JointTest
