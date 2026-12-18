module

public import Connes.MuxRules
public import Connes.Amplify.Table
public import Connes.Amplify.Labels
public import Connes.MuxCompass
public import Connes.NineGate
public import Connes.NineBob
public import Connes.MuxProduct
public import Connes.SquarePerfect

@[expose] public section
/-! NINE §5. A perfect commuting strategy before local compression.
The outer square only uses columns on Bob's side. -/
namespace MIPStar.Connes.Nine
open Square
open Win (sign colsign)
open Mux (adapt adapt_corr)
noncomputable section
variable {G : Type} [Group G] {j : G}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : CoStrategy J (J ⊕ J) I I E)

def columns : CoStrategy J J I I E where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := S.alice x
  bob y := S.bob (.inl y)
  alice_pos _ _ := S.alice_pos _ _
  bob_pos _ _ := S.bob_pos _ _
  alice_sum _ := S.alice_sum _
  bob_sum _ := S.bob_sum _
  comm _ _ _ _ := S.comm _ _ _ _

theorem columns_corr (x y : J) (a b : I) :
    (columns S).corr x y a b = S.corr x (.inl y) a b := rfl

end

def outer (j : G) (hj : j ≠ 1) := columns (Mux.compass j hj)

theorem outer_ok (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j)
    (x y : J) (a b : I) (h : sign a y ≠ colsign b y x) :
    (outer j hj).corr x y a b = 0 := by
  rw [outer,columns_corr]
  exact Mux.compass_ok hj hc x (.inl y) a b (by simp [Mux.compareBit,h])

variable {n m : ℕ} {c : Board n m}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : CoStrategy (Fin n) (Fin m) I I H}

end
end MIPStar.Connes.Nine
