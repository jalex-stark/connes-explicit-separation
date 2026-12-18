module

public import Connes.DoubleCopies
public import Connes.NineStrategy
public import Connes.MuxCompass
public import Connes.MuxProduct
public import Connes.MuxRules
public import Connes.SquarePerfect

@[expose] public section
/-! DOUBLE §6. Play two independent magic squares. At the resulting
slots, play the perfect strategy with mirrored rows. -/
namespace MIPStar.Connes.Double
open Square
open Duo (Site)
open Win (sign colsign)
open Mux (adapt adapt_corr)
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type} [Group G] {j : G} {n m : ℕ} [NeZero n] [NeZero m]
    (w : Roles) (p : Plan n m)

def pull {X Y Z W : Type} (S : CoStrategy X Y I I H)
    (f : Z → X) (g : W → Y) : CoStrategy Z W I I H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice u := S.alice (f u)
  bob v := S.bob (g v)
  alice_pos _ _ := S.alice_pos _ _
  bob_pos _ _ := S.bob_pos _ _
  alice_sum _ := S.alice_sum _
  bob_sum _ := S.bob_sum _
  comm _ _ _ _ := S.comm _ _ _ _

def payload (S : CoStrategy (Fin n) (Fin m ⊕ Fin n) I I H) : CoStrategy Slot Slot I I H :=
  pull S (fun u => (p.left u).getD 0) (fun v => (p.right v).getD (.inl 0))

variable {c : Weft.Play n m}

set_option maxHeartbeats 620000
attribute [local irreducible] Nine.outer in
theorem full (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (h : Good c) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (S : CoStrategy J J Reply Reply E),
      ∀ x y a b, check w (p.board c) x y a b = false → S.corr x y a b = 0 := by
  obtain ⟨E,_,_,_,S,hS⟩ := h
  let R := Nine.outer j hj
  refine ⟨_,_,_,_,adapt R (adapt (pull R w.row w.col) (payload p S)),?_⟩
  rintro x y ⟨a,i,u⟩ ⟨b,l,v⟩ bad
  rw [adapt_corr,adapt_corr]
  change R.corr x y a b * (R.corr (w.row (x,a)) (w.col (y,b)) i l *
    S.corr ((p.left ((x,a),i)).getD 0) ((p.right ((y,b),l)).getD (.inl 0)) u v) = 0
  by_cases e : sign a y = colsign b y x
  · by_cases f : sign i (w.col (y,b)) = colsign l (w.col (y,b)) (w.row (x,a))
    · simp only [check,test,e,f,decide_true,Bool.true_and,Plan.board] at bad
      cases t : p.left ((x,a),i) <;> cases z : p.right ((y,b),l) <;>
        simp only [t,z] at bad
      all_goals first | contradiction | rw [Option.getD_some,Option.getD_some,
        hS _ _ _ _ bad,mul_zero,mul_zero]
    · have l := Nine.outer_ok hj hc _ _ _ _ f
      change R.corr _ _ _ _ = 0 at l
      rw [l,zero_mul,mul_zero]
  · have l := Nine.outer_ok hj hc _ _ _ _ e
    change R.corr _ _ _ _ = 0 at l
    rw [l,zero_mul]

#print axioms full
end
end MIPStar.Connes.Double
