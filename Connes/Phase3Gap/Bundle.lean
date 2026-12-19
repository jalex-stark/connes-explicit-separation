import Connes.Phase3Gap.Bridge
import Connes.Phase3Gap.Payload

/-! Two nested magic squares on arbitrary finite question sets. At any
outer outcome we may omit the inner square entirely, and at an inner
outcome we may omit an unassigned payload. The finite coding check
does not need to unfold the whole acceptance table. -/
namespace MIPStar.Connes.Phase3Gap.Bundle
open Square Crown Amplify
open Tradeoff.Single (Reply Plan)
open Mux (Meter adapt adapt_corr)
open Win (sign colsign)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

abbrev Site (q : ℕ) := Fin q × I
abbrev Label := I × Reply

structure Axis (q a l : ℕ) where
  slot : Fin a → Site q
  active : Site q → Bool
  number : Site q → Fin a
  encode : Fin q → Label → Fin l
  decode : Fin q → Fin l → Label
  active_slot : ∀ u, active (slot u) = true
  number_slot : ∀ u, number (slot u) = u

structure Shape (q r a b l t : ℕ) where
  grid : Grid (Fin q) (Fin r)
  left : Axis q a l
  right : Axis r b t

variable {q r a b l t n m : ℕ} (o : Shape q r a b l t)
  (p : Plan a b n m) (c : Weft.Play n m)

def Axis.same (d : Axis q a l) (row : Site a → Option (Fin n))
    (x : Fin q) (u v : Label) : Prop :=
  v.1 = u.1 ∧ (d.active (x,u.1) = true → v.2.1 = u.2.1 ∧
    (row (d.number (x,u.1),u.2.1) ≠ none → v.2.2 = u.2.2))

instance (d : Axis q a l) (row : Site a → Option (Fin n)) (x : Fin q) (u v : Label) :
    Decidable (d.same row x u v) := by unfold Axis.same; infer_instance

def Axis.Safe (d : Axis q a l) (row : Site a → Option (Fin n)) : Prop :=
  ∀ (x : Fin q) (i j k : I), d.same row x (i,j,k) (d.decode x (d.encode x (i,j,k)))

def Shape.reach (o : Shape q r a b l t) : Mask (Fin a) (Fin b) :=
  fun x y => Duo.edge (o.grid.r (o.left.slot x).1,(o.left.slot x).2)
    (o.grid.c (o.right.slot y).1,(o.right.slot y).2)

instance (x : Fin a) (y : Fin b) : Decidable (o.reach x y) := by
  unfold Shape.reach
  infer_instance

def wrap (v : Test (Fin a) (Fin b) Reply Reply) : Test (Site q) (Site r) Reply Reply :=
  fun x y u w => if o.left.active x && o.right.active y then
    v (o.left.number x) (o.right.number y) u w else true

def test : Test (Fin q) (Fin r) (Fin l) (Fin t) :=
  fun x y u w => o.grid.check (wrap o (p.check c)) x y (o.left.decode x u) (o.right.decode y w)

def game := table (fun _ _ => 1) (test o p c)

theorem uniform (x : Fin q) (y : Fin r) : (game o p c).toGame.w x y = 1 := by
  change ((table (fun _ _ => 1) (test o p c)).weight x y : ℝ) = _
  rw [table_weight,Nat.cast_one]

theorem total : (game o p c).toGame.total = (q:ℝ)*r := by
  change (∑ x : Fin q, ∑ y : Fin r, (game o p c).toGame.w x y) = _
  simp only [uniform]
  simp

theorem positive [NeZero q] [NeZero r] : 0 < (game o p c).toGame.total := by
  rw [total]
  exact mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_pos.mpr (NeZero.pos r))

theorem spec (x : Fin q) (y : Fin r) (i : Fin l) (j : Fin t) :
    (game o p c).toGame.V x y i j =
      o.grid.check (wrap o (p.check c)) x y (o.left.decode x i) (o.right.decode y j) :=
  table_accept _ _ _ _ _ _

theorem same (x : Fin q) (y : Fin r) (u v w z : Label)
    (hu : o.left.same p.left x u w) (hv : o.right.same p.right y v z) :
    o.grid.check (wrap o (p.check c)) x y w z =
    o.grid.check (wrap o (p.check c)) x y u v := by
  rcases u with ⟨i,j,k⟩
  rcases v with ⟨a',b',c'⟩
  rcases w with ⟨i',j',k'⟩
  rcases z with ⟨x',y',z'⟩
  simp only [Axis.same] at hu hv
  obtain ⟨rfl,hu⟩ := hu
  obtain ⟨rfl,hv⟩ := hv
  simp only [Grid.check,wrap,Bool.and_eq_true]
  split
  · rename_i e
    obtain ⟨rfl,hu⟩ := hu e.1
    obtain ⟨rfl,hv⟩ := hv e.2
    simp only [Plan.check,Plan.board]
    split
    · rename_i h g
      rw [hu (by rw [h]; simp),hv (by rw [g]; simp)]
    · rfl
  · rfl

theorem faithful (f : o.left.Safe p.left) (g : o.right.Safe p.right)
    (x : Fin q) (y : Fin r) (u v : Label) :
    test o p c x y (o.left.encode x u) (o.right.encode y v) =
    o.grid.check (wrap o (p.check c)) x y u v :=
  same o p c x y _ _ _ _ (f x u.1 u.2.1 u.2.2) (g y v.1 v.2.1 v.2.2)

attribute [local irreducible] Nine.outer in
theorem perfect [NeZero q] [NeZero r] [NeZero a] [NeZero b] [NeZero n] [NeZero m]
    {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j)
    (hg : Double.Good c) (f : o.left.Safe p.left) (g : o.right.Safe p.right) :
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
  rw [table_accept,faithful _ _ _ f g] at bad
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

theorem restrict {d k : ℕ} {T : Rect d k} {δ : ℝ}
    {v : Test (Fin a) (Fin b) Reply Reply}
    {P : Site q → Meter Reply d} {Q : Site r → Meter Reply k}
    (s : Errors (o.grid.pass full) (wrap o v) P Q T δ) :
    Errors o.reach v (fun i => P (o.left.slot i)) (fun j => Q (o.right.slot j)) T δ := by
  refine ⟨s.pos,?_⟩
  intro U W _ _ _ _ i j h f g u z bad
  apply s.hit (o.left.slot i) (o.right.slot j) ⟨trivial,h⟩ f g u z
  intro e l' hu hz
  simpa only [wrap,Axis.active_slot,Bool.true_and,if_true,Axis.number_slot] using bad e l' hu hz

#print axioms faithful
#print axioms perfect
#print axioms restrict
end MIPStar.Connes.Phase3Gap.Bundle
