import Connes.ShardComplete
import Connes.DoubleFirst

/-! A second magic square can use just one sign at some sites. We retain a
pair of axes per site, allowing the same axis twice. A payload comparison
is useful only where the two classes of reports and the crossing force
the exact pair of old slots. -/
namespace MIPStar.Connes.Phase3Small
open Square
open Double (Slot Letter Reply Readout Roles Test bitA bitB)
open Duo (Site edge)

abbrev Label := Bool × Bool

/-- The inner row and column at each outer site and locally readable signs. -/
structure Frame where
  w : Roles
  a : Site → J × J
  b : Site → J × J

namespace Frame
variable (p : Frame) (c : Test) {l t : ℕ}

def left (u : Site) (a : I) : Label :=
  (bitA (p.a u).1 a, bitA (p.a u).2 a)

def right (v : Site) (b : I) : Label :=
  (bitB (p.w.col v) (p.b v).1 b, bitB (p.w.col v) (p.b v).2 b)

def cross (u v : Site) (a b : I) : Prop :=
  bitA (p.w.col v) a = bitB (p.w.col v) (p.w.row u) b

instance (u v : Site) (a b : I) : Decidable (p.cross u v a b) := by
  unfold cross
  infer_instance

/-- A possible completion of the two reported classes passes the inner test. -/
def test (u v : Site) (i j : Letter) : Bool :=
  decide (∃ a b : I, p.left u a = p.left u i.1 ∧ p.right v b = p.right v j.1 ∧
    p.cross u v a b ∧ c (u,a) (v,b) i.2 j.2 = true)

/-- The outer crossing is always checked without omitting either sign. -/
def check (x y : J) (a b : Reply) : Bool :=
  decide (edge (x,a.1) (y,b.1)) && p.test c (x,a.1) (y,b.1) a.2 b.2

noncomputable def played (f : Readout l) (g : Readout t) :
    Game J J (Fin l) (Fin t) where
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  V x y a b := p.check c x y (f x a) (g y b)

theorem total (f : Readout l) (g : Readout t) : (p.played c f g).total = 9 := by
  simp [Game.total, played, J]
  norm_num

/-- A link is available for synchronization when both endpoint reports
determine the crossing bit. -/
def link (u v : Site) : Prop :=
  edge u v ∧
  (∀ a i, p.left u a = p.left u i → bitA (p.w.col v) a = bitA (p.w.col v) i) ∧
  (∀ b j, p.right v b = p.right v j →
    bitB (p.w.col v) (p.w.row u) b = bitB (p.w.col v) (p.w.row u) j)

instance (u v : Site) : Decidable (p.link u v) := by unfold link; infer_instance

def bridge (u v a b : Site) : Prop :=
  p.w.row a = p.w.row u ∧ p.w.col b = p.w.col v ∧
  p.link u b ∧ p.link a b ∧ p.link a v

instance (u v a b : Site) : Decidable (p.bridge u v a b) := by
  unfold bridge
  infer_instance

def path (u v : Site) : Prop := ∃ a b : Site, p.bridge u v a b

/-- The three representative rows and columns must see all nine crossings.
Other sites need paths only for their own reported axes. -/
structure Centers where
  x : J → Site
  y : J → Site
  rx : ∀ i, p.w.row (x i) = i
  cy : ∀ j, p.w.col (y j) = j
  cells : ∀ i j, p.path (x i) (y j)
  first : ∀ u, p.path u (y (p.a u).1) ∧ p.path u (y (p.a u).2)
  last : ∀ v, p.path (x (p.b v).1) v ∧ p.path (x (p.b v).2) v

/-- A routed pair is certified by unique completion on its two classes.
It need not be a synchronization link. -/
def usable (u v : Slot) : Prop :=
  Double.reach p.w u v ∧
  ∀ i j, p.left u.1 i = p.left u.1 u.2 → p.right v.1 j = p.right v.1 v.2 →
    p.cross u.1 v.1 i j → i = u.2 ∧ j = v.2

instance (u v : Slot) : Decidable (p.usable u v) := by unfold usable; infer_instance

end Frame
end MIPStar.Connes.Phase3Small
