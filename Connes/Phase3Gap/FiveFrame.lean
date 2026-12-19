import Connes.Phase3Gap.Payload

/-! A second square with two active outcomes at each of five questions.
Inactive outcomes keep the sign test but discard the answer to the inner game.
The three inner representative questions have outer color and answer zero. -/
namespace MIPStar.Connes.Phase3Gap.Five
open Square Crown Amplify
open Tradeoff.Single (Reply)
open Mux (Meter adapt adapt_corr)
open Win (sign colsign)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

abbrev Q := Fin 5
abbrev L := Fin 10
abbrev A := Fin 34
abbrev V := Test L L Reply Reply
abbrev Site := Q × I

def color (x : Q) : J := if x.val < 3 then 0 else if x = 3 then 1 else 2
def center (j : J) : Q := if j = 0 then 0 else if j = 1 then 3 else 4
def outer : Grid Q Q := ⟨color,color,center,center,by decide,by decide⟩

def slot (x : L) : Site :=
  if h : x.val < 3 then (⟨x.val,by omega⟩,0)
  else if h' : x.val < 6 then (⟨x.val-3,by omega⟩,1)
  else (⟨x.val / 2,by omega⟩,⟨x.val % 2,by omega⟩)

def active (u : Site) : Bool := decide (u.2.val < 2)
def number (u : Site) : L :=
  if h : u.1.val < 3 then ⟨u.1.val + 3 * (u.2.val % 2),by omega⟩
  else ⟨2*u.1.val + u.2.val % 2,by omega⟩

theorem active_slot : ∀ x : L, active (slot x) = true := by decide +kernel
theorem number_slot : ∀ x : L, number (slot x) = x := by decide +kernel

def reach (i j : L) : Prop :=
  Duo.edge (color (slot i).1,(slot i).2) (color (slot j).1,(slot j).2)
instance (i j : L) : Decidable (reach i j) := by unfold reach; infer_instance

def rep (i : J) : L := ⟨i.val,by omega⟩

theorem connected (g : Grid L L) (hx : g.x = rep) (hy : g.y = rep) :
    g.Covers reach where
  first := by rw [hy]; decide +kernel
  last := by rw [hx]; decide +kernel

def wrap (v : V) : Test Site Site Reply Reply :=
  fun x y a b => if active x && active y then v (number x) (number y) a b else true

def encode (u : I × Reply) : A :=
  if h : u.1.val < 2 then
    ⟨u.1.val * 16 + u.2.1.val * 4 + u.2.2.val,by omega⟩
  else ⟨30 + u.1.val,by omega⟩

def decode (a : A) : I × Reply :=
  if h : a.val < 32 then
    (⟨a.val/16,by omega⟩,⟨a.val/4%4,by omega⟩,⟨a.val%4,by omega⟩)
  else (⟨a.val-30,by omega⟩,0,0)

theorem decode_encode :
    ∀ i : I, ∀ u v : I, decode (encode (i,u,v)) =
      (i, if i.val < 2 then (u,v) else (0,0)) := by decide +kernel

def test (v : V) : Test Q Q A A :=
  fun x y a b => outer.check (wrap v) x y (decode a) (decode b)

theorem faithful (v : V) (x y : Q) (u w : I × Reply) :
    test v x y (encode u) (encode w) = outer.check (wrap v) x y u w := by
  rcases u with ⟨i,s,t⟩
  rcases w with ⟨j,m,n⟩
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
    simp [test,decode_encode,Grid.check,wrap,active,hi,hj]

def game (v : V) := table (fun _ _ => 1) (test v)

theorem uniform (v : V) (x y : Q) : (game v).toGame.w x y = 1 := by
  change ((table (fun _ _ => 1) (test v)).weight x y : ℝ) = _
  rw [table_weight,Nat.cast_one]

theorem total (v : V) : (game v).toGame.total = 25 := by
  change (∑ x : Q, ∑ y : Q, (game v).toGame.w x y) = _
  simp only [uniform]
  norm_num [Q]

theorem spec (v : V) (x y : Q) (a b : A) :
    (game v).toGame.V x y a b = outer.check (wrap v) x y (decode a) (decode b) :=
  table_accept _ _ _ _ _ _

/- Lift a perfect strategy, then group the unused replies. -/
attribute [local irreducible] Nine.outer in
theorem perfect {G : Type} [Group G] {j : G} (hj : j ≠ 1)
    (hc : ∀ g : G, j*g = g*j) {v : V} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : CoStrategy L L Reply Reply H)
    (good : ∀ x y a b, v x y a b = false → S.corr x y a b = 0) :
    (game v).coValue = 1 := by
  let R := Nine.outer j hj
  let S' := Tradeoff.SingleRect.pullStrat S number number
  change (game v).toGame.coValue = 1
  apply Nine.regroup (adapt (Double.pull R color color) S') (fun _ => encode)
    (fun _ => encode) _ (by rw [total]; norm_num)
  rintro x y ⟨a,u⟩ ⟨b,w⟩ bad
  change (table (fun _ _ => 1) (test v)).toGame.V x y (encode (a,u)) (encode (b,w)) = false at bad
  rw [table_accept,faithful] at bad
  rw [adapt_corr]
  change R.corr (color x) (color y) a b * S.corr (number (x,a)) (number (y,b)) u w = 0
  by_cases e : sign a (color y) = colsign b (color y) (color x)
  · change (decide (sign a (color y) = colsign b (color y) (color x)) &&
      wrap v (x,a) (y,b) u w) = false at bad
    simp only [e,decide_true,Bool.true_and,wrap] at bad
    split at bad
    · rw [good _ _ _ _ bad,mul_zero]
    · contradiction
  · have z := Nine.outer_ok hj hc (color x) (color y) a b e
    change R.corr _ _ _ _ = 0 at z
    rw [z,zero_mul]

#print axioms connected
#print axioms faithful
#print axioms perfect
end MIPStar.Connes.Phase3Gap.Five
