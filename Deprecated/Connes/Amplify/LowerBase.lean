import Deprecated.Connes.Amplify.Power
import LeanMipstar.ParRep.Anchor

/-! A perfect commuting strategy extends across anchors and all powers. -/
namespace MIPStar.Connes.Amplify

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem perfect_pow (G : Game X Y A B) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : CoStrategy X Y A B H)
    (h : G.winProb S.corr = 1) (n : ℕ) : (G.pow n).coValue = 1 := by
  obtain ⟨_,_,_,_,T,ht⟩ := qc_power S n
  apply le_antisymm (G.pow n).coValue_le_one
  have t := (G.pow n).le_coValue T
  rwa [ht,Game.winProb_pow_prodCorr,h,one_pow] at t

variable [Nonempty A] [Nonempty B]

theorem nonzero_of_perfect (G : Game X Y A B) (hg : G.coValue = 1) : G.total ≠ 0 := by
  obtain ⟨_,_,_,_,S,h⟩ := G.coValue_attained
  intro ht
  simp [Game.winProb,Game.μ,ht,hg] at h

end MIPStar.Connes.Amplify
