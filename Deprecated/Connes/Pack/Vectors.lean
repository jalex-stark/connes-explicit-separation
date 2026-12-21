import Connes.Pack.Vectors
import Deprecated.Connes.Pack.Blend

/-! Declarations formerly in `Connes.Pack.Vectors` that no main theorem uses. -/

/-! The inactive projection of either trit coincides on the state
with the active projection of the other. The packed POVM thus acts
there exactly as its four visible slots. -/
namespace MIPStar.Connes.Pack

open Square Trit
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {d w : ℕ} {s : Layout d w}

variable [CompleteSpace H]
namespace Source
variable (L : Source s H)

theorem zero_swap (i : Fin (d*2)) (a b : J) (h : a ≠ b) :
    L.T.bob i a (L.S.alice i b L.S.ψ) = 0 := by
  rw [← apply_comm (L.cross _ _ _ _)]
  exact L.zero _ _ _ h.symm

variable (g : paired s = true)
include g

theorem right_vec (x : Fin d) (a : I) :
    join L.T.bob x a L.S.ψ = L.vector x a := by
  have k := L.complement g x
  rw [L.mirror,L.mirror] at k
  have r := joined x L.T.bob_sum k (fun i j => (L.mirror i j).symm)
    (fun i j a b => (L.cross j i b a).symm) L.zero_swap a
  exact r.trans (L.mirror _ _).symm

#print axioms right_vec

end Source
end
end MIPStar.Connes.Pack
