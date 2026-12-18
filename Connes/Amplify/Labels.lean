module

public import LeanMipstar.Game.Basic

@[expose] public section
/-! Four independent alphabet bijections. Compare the symmetric
construction in LeanMipstar/Tables/Renaming.lean. -/
namespace MIPStar.Connes.Amplify

variable {X Y A B X' Y' A' B' : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']

structure Labels (G : Game X Y A B) (H : Game X' Y' A' B') where
  x : X ≃ X'
  y : Y ≃ Y'
  a : A ≃ A'
  b : B ≃ B'
  law : ∀ i j, H.μ (x i) (y j) = G.μ i j
  accept : ∀ i j u v, H.V (x i) (y j) (a u) (b v) = G.V i j u v

namespace Labels

variable {G : Game X Y A B} {H : Game X' Y' A' B'} (e : Labels G H)

def symm : Labels H G where
  x := e.x.symm
  y := e.y.symm
  a := e.a.symm
  b := e.b.symm
  law i j := by simpa using (e.law (e.x.symm i) (e.y.symm j)).symm
  accept i j u v := by
    simpa using (e.accept (e.x.symm i) (e.y.symm j) (e.a.symm u) (e.b.symm v)).symm

theorem win {p : Corr X Y A B} {q : Corr X' Y' A' B'}
    (h : ∀ i j u v, q (e.x i) (e.y j) (e.a u) (e.b v) = p i j u v) :
    G.winProb p = H.winProb q := by
  unfold Game.winProb
  refine Fintype.sum_equiv e.x _ _ fun i => Fintype.sum_equiv e.y _ _ fun j => ?_
  rw [e.law]
  congr 1
  refine Fintype.sum_equiv e.a _ _ fun u => Fintype.sum_equiv e.b _ _ fun v => ?_
  rw [e.accept,h]

private def change {I : Type} [Fintype I] [DecidableEq I]
    (f : A ≃ A') (p : POVM A I) : POVM A' I where
  E u := p.E (f.symm u)
  posSemidef u := p.posSemidef (f.symm u)
  sum_eq_one := (f.symm.sum_comp p.E).trans p.sum_eq_one

include e
theorem q_le : G.qValue ≤ H.qValue := by
  refine G.qValue_le H.qValue_nonneg fun I J _ _ _ _ S => ?_
  let T : QStrategy X' Y' A' B' I J :=
    { ψ := S.ψ, norm_ψ := S.norm_ψ
      alice i := change e.a (S.alice (e.x.symm i))
      bob j := change e.b (S.bob (e.y.symm j)) }
  apply le_trans _ (H.le_qValue T)
  exact (e.win fun i j u v => by simp only [QStrategy.corr,T,change,Equiv.symm_apply_apply]).le

theorem co_le : G.coValue ≤ H.coValue := by
  refine G.coValue_le H.coValue_nonneg fun K _ _ _ S => ?_
  let T : CoStrategy X' Y' A' B' K :=
    { ψ := S.ψ, norm_ψ := S.norm_ψ
      alice i u := S.alice (e.x.symm i) (e.a.symm u)
      bob j v := S.bob (e.y.symm j) (e.b.symm v)
      alice_pos _ _ := S.alice_pos _ _
      bob_pos _ _ := S.bob_pos _ _
      alice_sum _ := (e.a.symm.sum_comp (S.alice _)).trans (S.alice_sum _)
      bob_sum _ := (e.b.symm.sum_comp (S.bob _)).trans (S.bob_sum _)
      comm _ _ _ _ := S.comm _ _ _ _ }
  apply le_trans _ (H.le_coValue T)
  exact (e.win fun i j u v => by simp only [CoStrategy.corr,T,Equiv.symm_apply_apply]).le

theorem q_eq : G.qValue = H.qValue := le_antisymm e.q_le e.symm.q_le
theorem co_eq : G.coValue = H.coValue := le_antisymm e.co_le e.symm.co_le

#print axioms q_eq
#print axioms co_eq
end Labels
end MIPStar.Connes.Amplify
