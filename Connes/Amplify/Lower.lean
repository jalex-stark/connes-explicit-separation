import Connes.Amplify.Power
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

theorem anchored_perfect (G : Game X Y A B) (hg : G.coValue = 1)
    (α : unitInterval) (n : ℕ) : ((G.anchor α).pow n).coValue = 1 := by
  have ht := nonzero_of_perfect G hg
  obtain ⟨x⟩ : Nonempty X := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    exact ht (by simp [Game.total])
  obtain ⟨y⟩ : Nonempty Y := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    exact ht (by simp [Game.total])
  obtain ⟨H,_,_,_,S,h⟩ := G.coValue_attained
  let T : CoStrategy (Option X) (Option Y) A B H :=
    { ψ := S.ψ, norm_ψ := S.norm_ψ
      alice u := S.alice (u.getD x)
      bob v := S.bob (v.getD y)
      alice_pos _ _ := S.alice_pos _ _
      bob_pos _ _ := S.bob_pos _ _
      alice_sum _ := S.alice_sum _
      bob_sum _ := S.bob_sum _
      comm _ _ _ _ := S.comm _ _ _ _ }
  apply perfect_pow _ T _ n
  rw [Game.winProb_anchor G α ht T.corr_isProb,show Game.restrictCorr T.corr = S.corr from rfl,h,hg]
  ring

#print axioms anchored_perfect
end MIPStar.Connes.Amplify
