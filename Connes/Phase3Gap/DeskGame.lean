import Connes.Phase3Gap.DeskBound
import Connes.Phase3Small.PublicBases

open MIPStar.Connes.Phase3Small

/-! A new choice of centers and cost accounting for the original D.
Both complete reports are retained at every site. Only the rejection
proof groups the copied answers by a single bit. -/
namespace MIPStar.Connes.Phase3Gap.DPrice.BoardD
open Square
open Duo (Site site number)
open Double (Slot)
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

def xs : List (ℕ) :=
  [2, 9, 5]

def ys : List (ℕ) :=
  [3, 5, 11]

def axesA : List (J × J) :=
  [(1, 0), (2, 0), (0, 1), (0, 2), (1, 2), (1, 2), (0, 2), (1, 0), (0, 1), (0, 1), (2, 0), (1, 0)]

def axesB : List (J × J) :=
  [(2, 1), (0, 1), (0, 2), (0, 1), (0, 1), (0, 1), (1, 0), (2, 0), (1, 0), (2, 0), (0, 1), (0, 1)]

def cell : List (ℕ × ℕ) :=
  [(2, 3), (2, 5), (2, 11), (9, 3), (9, 5), (9, 11), (7, 7), (5, 5), (5, 11)]

def rowPaths : List (ℕ × ℕ) :=
  [(0, 5), (2, 4), (1, 11), (3, 7), (2, 3), (2, 5), (3, 3), (2, 2), (7, 10), (5, 2), (5, 5), (5, 11), (6, 3), (6, 11), (7, 5), (7, 3), (8, 3), (7, 10), (9, 3), (9, 5), (10, 11), (6, 4), (11, 5), (6, 9)]

def colPaths : List (ℕ × ℕ) :=
  [(5, 0), (9, 0), (0, 5), (11, 5), (2, 2), (5, 2), (2, 3), (9, 3), (2, 4), (6, 3), (2, 5), (9, 5), (9, 6), (1, 10), (5, 7), (3, 3), (9, 8), (3, 2), (5, 9), (3, 3), (2, 10), (11, 5), (2, 11), (9, 11)]

def source := Original.frame Double.First.w
def frame : Frame where
  w := source.w
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

def x (i : J) := site (xs.getD i.val 0)
def y (j : J) := site (ys.getD j.val 0)

def route (u v : Site) (z : ℕ × ℕ) :=
  decide (frame.bridge u v (site z.1) (site z.2))

theorem path_of {u v : Site} {z : ℕ × ℕ} (h : route u v z = true) : frame.path u v :=
  ⟨site z.1,site z.2,of_decide_eq_true h⟩

theorem center : ∀ i j : J, route (x i) (y j) (cell.getD (3*i.val+j.val) (0,0)) =
    true := by decide +kernel

theorem across : ∀ (i : J) (a : I),
    route (i,a) (y (frame.a (i,a)).1) (rowPaths.getD (2*number (i,a)) (0,0)) = true ∧
    route (i,a) (y (frame.a (i,a)).2) (rowPaths.getD (2*number (i,a)+1) (0,0)) = true :=
  by decide +kernel

theorem back : ∀ (j : J) (b : I),
    route (x (frame.b (j,b)).1) (j,b) (colPaths.getD (2*number (j,b)) (0,0)) = true ∧
    route (x (frame.b (j,b)).2) (j,b) (colPaths.getD (2*number (j,b)+1) (0,0)) = true :=
  by decide +kernel

def centers : frame.Centers where
  x := x
  y := y
  rx := by decide
  cy := by decide
  cells i j := path_of (center i j)
  first u := ⟨path_of (across u.1 u.2).1,path_of (across u.1 u.2).2⟩
  last v := ⟨path_of (back v.1 v.2).1,path_of (back v.1 v.2).2⟩

theorem left : ∀ u i j, frame.left u i = frame.left u j ↔ i=j := by decide +kernel
theorem right : ∀ v i j, frame.right v i = frame.right v j ↔ i=j := by decide +kernel

def mask : Mask := ⟨frame,frame.left,frame.right,fun _ _ _ e => e,fun _ _ _ e => e⟩

theorem paths : mask.Paths centers :=
  ⟨fun u _ => ⟨0,u,u,.inl (fun _ => Iff.rfl)⟩,
    fun v _ => ⟨0,v,v,.inl (fun _ => Iff.rfl)⟩⟩

theorem priced : DPrice.Fits centers := by decide +kernel

abbrev old := Double.First.p
abbrev base := Weft.Equal.board

def branch (y : Fin 41) (a : I) : I :=
  if y.val < 31 then if base.check 0 y a 0 then 1 else 0 else a
def pick (x y : Fin 41) := if x=0 then branch y else id

def sheet : Relay 41 41 := ⟨old,fun _ => id,fun _ => id,
    fun x _ => old.mirror x,pick,pick⟩

theorem cls (y : Fin 41) (i b a : I) (h : branch y i = branch y a)
    (q : base.check 0 y i b = true) : base.check 0 y a b = true :=
  (show ∀ (y : Fin 41) (i b a : I), branch y i = branch y a →
    base.check 0 y i b = true → base.check 0 y a b = true by decide +kernel) y i b a h q

theorem collapse : sheet.board base = old.board base := by
  funext u v a b
  simp [Relay.board,sheet]

theorem usable {u v : Slot} (h : Double.reach Double.First.w u v) : mask.usable u v :=
  ⟨h,fun _ _ p q _ => ⟨(left _ _ _).mp p,(right _ _ _).mp q⟩⟩

theorem valid : sheet.Valid mask base := by
  intro x y e
  have z := Double.First.layout
  obtain ⟨b,c,q⟩ := z.all x y e
  have lift (u : Slot) (p : old.left u = some x) (t : old.right (old.mirror x) = some (.inr x))
      (i j : I) (h : sheet.board base u (old.mirror x) i j = true) : pick x y i = pick x y j := by
    rw [collapse,Double.Plan.board,p,t] at h
    exact congrArg _ (of_decide_eq_true h rfl)
  refine ⟨usable c,?_,?_⟩
  · rcases q with r|⟨m,n,g⟩
    · exact .inl r
    · exact .inr ⟨usable n,usable g,lift _ (z.first x) m,lift _ b m⟩
  · intro a b' i eq pass
    have h : old.board base (old.pass x y) (old.y y) i b' = true := by
      rw [← collapse]; exact pass
    have bb : old.left (old.pass x y) = some x := b
    have yy : old.right (old.y y) = some (.inl y) := z.last y
    rw [Double.Plan.board,bb,yy] at h
    change base.check x y i b' = true at h
    change pick x y i = pick x y a at eq
    by_cases p : x=0
    · subst x
      exact cls _ _ _ _ eq h
    · simp only [pick,if_neg p,id_eq] at eq
      rwa [← eq]

theorem price : DPrice.Supports (w:=mask) centers sheet Weft.Equal.plan Braid.Frame.table :=
  by decide +kernel

theorem same {n m : ℕ} (x : Double.Readout n) (y : Double.Readout m) :
    mask.played (sheet.board base) x y = Double.played Double.First.w (old.board base) x y := by
  rw [collapse,← Original.played]
  have h : frame.check (old.board base) = source.check (old.board base) := by
    funext i j a b
    simp only [Frame.check,Frame.test,Frame.cross,left,right,source,Original.left,Original.right]
    rfl
  change frame.played (old.board base) x y = source.played (old.board base) x y
  unfold Frame.played
  rw [h]

#print axioms valid
#print axioms priced
#print axioms price
#print axioms same
end MIPStar.Connes.Phase3Gap.DPrice.BoardD
