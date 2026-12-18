module

public import Connes.SquareGame
public import Connes.SquareScore
public import Connes.Win.Main

@[expose] public section
/-! SQUARES §2. A finite list of group equalities implies the exact
trusted score of a commuting strategy. -/
namespace MIPStar.Connes.Square.Board

open Win
noncomputable section
variable {n m : ℕ} {G : Type} [Group G] {c : Board n m}
  {j : G} {z : Fin m → K → G} {v : Fin n → I → G}

/-- Group equation tested by a single slot, in physical orientation. -/
def SlotOK (j : G) (z : Fin m → K → G) (v : I → G) (t : J) (p : K)
    (q : Option (Fin m × Bool)) : Prop :=
  match q with
  | none => True
  | some (y,f) => v (ends t p).1 * (v (ends t p).2)⁻¹ = (if f then j else 1) * z y p

/-- Every gate is a potential on the four vertices with these edge values. -/
def Fits (c : Board n m) (j : G) (z : Fin m → K → G) (v : Fin n → I → G) :=
  ∀ x t p, SlotOK j z (v x) t p (c.slot x t p)

theorem Fits.forbidden (h : c.Fits j z v) (x : Fin n) (y : Fin m) (a b : I)
    (e : c.check x y a b = false) :
    Forbidden j (c.row x) (v x) (c.col y) (c.color y) (z y) a b := by
  unfold check at e
  cases hr : c.row x with
  | some i =>
    rw [hr] at e
    cases hc : c.col y with
    | some t =>
      refine .magic i t rfl rfl ?_
      simpa only [hc,beq_eq_false_iff_ne] using e
    | none =>
      simp only [hc,decide_eq_false_iff_not,not_or,not_not] at e
      exact .miss (congrArg some e.1) e.2.1 e.2.2
  | none =>
    rw [hr] at e
    dsimp only at e
    have u := h x (c.color y) (side (c.col y) b)
    cases hs : c.slot x (c.color y) (side (c.col y) b) with
    | none => simp only [hs,Bool.true_eq_false] at e
    | some d =>
      obtain ⟨y',f⟩ := d
      rw [hs] at u
      simp only [hs,decide_eq_false_iff_not,not_or,not_not] at e
      have r := e.1
      subst y'
      exact .gate f rfl u e.2

/-- An exact solution for the signs gives commuting value one. -/
theorem co_one (hj : j ≠ 1) (hj₂ : j*j = 1) (hc : ∀ g : G, j*g = g*j)
    (a : ∀ y t, c.col y = some t → ∀ p, z y p = 1) (h : c.Fits j z v) :
    c.game.coValue = 1 := by
  obtain ⟨H,_,_,_,S,hS⟩ := Win.perfect j hj hj₂ hc c.row v c.col c.color z
    (fun y t p => ⟨c.matchCol y t p,a y t p⟩)
  have e : c.played.winProb S.corr = 1 := by
    apply perfect_score c.total_pos.ne' S.corr_isProb
    intro x y w a b bad
    have u := (c.weight_pos x y).mp w
    apply hS
    apply h.forbidden
    cases r : c.check x y a b with
    | false => rfl
    | true =>
      have k := (c.win_iff x y a b).mpr ⟨u,r⟩
      rw [k] at bad
      contradiction
  exact le_antisymm c.played.coValue_le_one (e.ge.trans (c.played.le_coValue S))

#print axioms co_one

end
end MIPStar.Connes.Square.Board
