import Connes.Phase3Gap.Bundle

/-! Finite encoders may choose a representative of any class of payload
answers preserving the test. Unoccupied slots require no payload. -/
namespace MIPStar.Connes.Phase3Gap.Bundle
open Square Crown Amplify
open Tradeoff.Single (Reply Plan)
open Mux (Meter adapt adapt_corr)
open Win (sign colsign)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {q r a b l t n m : ℕ} (o : Shape q r a b l t)
  (p : Plan a b n m) (c : Weft.Play n m)

abbrev Relation (n : ℕ) := Fin n → I → I → Prop

def Axis.agree (d : Axis q a l) (R : Relation n) (row : Site a → Option (Fin n))
    (x : Fin q) (u v : Label) : Prop :=
  v.1 = u.1 ∧ (d.active (x,u.1) = true → v.2.1 = u.2.1 ∧
    (match row (d.number (x,u.1),u.2.1) with
    | none => True
    | some i => R i u.2.2 v.2.2))

instance (d : Axis q a l) (R : Relation n) [∀ i a b, Decidable (R i a b)]
    (row : Site a → Option (Fin n)) (x : Fin q) (u v : Label) :
    Decidable (d.agree R row x u v) := by
  unfold Axis.agree
  cases row (d.number (x,u.1),u.2.1) <;> dsimp <;> infer_instance

def Axis.SafeAs (d : Axis q a l) (R : Relation n) (row : Site a → Option (Fin n)) : Prop :=
  ∀ (x : Fin q) (i j k : I), d.agree R row x (i,j,k) (d.decode x (d.encode x (i,j,k)))

def Compatible (R : Relation n) (S : Relation m) : Prop :=
  ∀ x y u u' v v', R x u u' → S y v v' → c.check x y u' v' = c.check x y u v

variable {R : Relation n} {S : Relation m}

theorem weak_same (ok : Compatible c R S) (x : Fin q) (y : Fin r) (u v w z : Label)
    (hu : o.left.agree R p.left x u w) (hv : o.right.agree S p.right y v z) :
    o.grid.check (wrap o (p.check c)) x y w z =
    o.grid.check (wrap o (p.check c)) x y u v := by
  rcases u with ⟨i,j,k⟩
  rcases v with ⟨a',b',c'⟩
  rcases w with ⟨i',j',k'⟩
  rcases z with ⟨x',y',z'⟩
  simp only [Axis.agree] at hu hv
  obtain ⟨rfl,hu⟩ := hu
  obtain ⟨rfl,hv⟩ := hv
  simp only [Grid.check,wrap,Bool.and_eq_true]
  split
  · rename_i e
    obtain ⟨rfl,hu⟩ := hu e.1
    obtain ⟨rfl,hv⟩ := hv e.2
    simp only [Plan.check,Plan.board]
    split
    · rename_i i j h g
      rw [h] at hu
      rw [g] at hv
      rw [ok i j k k' c' z' hu hv]
    · rfl
  · rfl

theorem weak_faithful (ok : Compatible c R S) (f : o.left.SafeAs R p.left) (g : o.right.SafeAs S p.right)
    (x : Fin q) (y : Fin r) (u v : Label) :
    test o p c x y (o.left.encode x u) (o.right.encode y v) =
    o.grid.check (wrap o (p.check c)) x y u v :=
  weak_same o p c ok x y _ _ _ _ (f x u.1 u.2.1 u.2.2) (g y v.1 v.2.1 v.2.2)

attribute [local irreducible] Nine.outer in
theorem weak_perfect (ok : Compatible c R S) [NeZero q] [NeZero r] [NeZero a] [NeZero b] [NeZero n] [NeZero m]
    {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j)
    (hg : Double.Good c) (f : o.left.SafeAs R p.left) (g : o.right.SafeAs S p.right) :
    (game o p c).coValue = 1 := by
  obtain ⟨_,_,_,_,S,good⟩ := Tradeoff.Single.perfect_strat p c hj hc hg
  let R := Nine.outer j hj
  let S' := Tradeoff.SingleRect.pullStrat S o.left.number o.right.number
  change (game o p c).toGame.coValue = 1
  apply Nine.regroup (adapt (Double.pull R o.grid.r o.grid.c) S') o.left.encode
    o.right.encode _ (positive o p c).ne'
  rintro x y ⟨i,u⟩ ⟨h,w⟩ bad
  change (table (fun _ _ => 1) (test o p c)).toGame.V x y
    (o.left.encode x (i,u)) (o.right.encode y (h,w)) = false at bad
  rw [table_accept,weak_faithful _ _ _ ok f g] at bad
  rw [adapt_corr]
  change R.corr (o.grid.r x) (o.grid.c y) i h *
    S.corr (o.left.number (x,i)) (o.right.number (y,h)) u w = 0
  by_cases e : sign i (o.grid.c y) = colsign h (o.grid.c y) (o.grid.r x)
  · change (decide (sign i (o.grid.c y) = colsign h (o.grid.c y) (o.grid.r x)) &&
      wrap o (p.check c) (x,i) (y,h) u w) = false at bad
    simp only [e,decide_true,Bool.true_and,wrap] at bad
    split at bad
    · rw [good _ _ _ _ bad,mul_zero]
    · contradiction
  · have z := Nine.outer_ok hj hc (o.grid.r x) (o.grid.c y) i h e
    change R.corr _ _ _ _ = 0 at z
    rw [z,zero_mul]

#print axioms weak_faithful
#print axioms weak_perfect
end MIPStar.Connes.Phase3Gap.Bundle
