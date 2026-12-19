import Connes.Phase3Wing.NestCode

/-! A routing certificate for all 185 pairs and all 96 needed paths of
length three. Each payload question has a unique slot. -/
namespace MIPStar.Connes.Phase3Wing.Nest
open Square Phase3Gap BlockWing.Span
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def site (n : ℕ) : Site := (Duo.symbol (n/4),Duo.symbol n)
def siteNum (s : Site) := 4*s.1.val+s.2.val
def slot (n : ℕ) : Slot := (site (n/4),Duo.symbol n)
def slotNum (s : Slot) := 4*siteNum s.1+s.2.val

def rOuter : List J := [
  0,1,2,1]

def cOuter : List J := [
  0,1,2,2]

def rInner : List J := [
  0,0,0,0,2,2,1,2,
  2,1,1,1,2,2,1,2]

def cInner : List J := [
  2,1,2,0,0,1,1,0,
  2,0,1,2,2,0,1,2]

def rowCenters : List ℕ := [
  0,6,4]

def colCenters : List ℕ := [
  3,1,2]

def acrossList : List (ℕ × ℕ) := [
  (2, 4),(0, 1),(3, 8),(3, 7),(0, 1),(2, 11),(2, 3),(0, 5),
  (2, 2),(2, 3),(1, 6),(2, 2),(8, 4),(7, 10),(4, 0),(7, 7),
  (7, 5),(4, 0),(6, 3),(6, 1),(10, 11),(7, 3),(7, 1),(4, 8),
  (7, 3),(7, 10),(4, 0),(6, 3),(6, 6),(10, 8),(6, 4),(6, 1),
  (10, 2),(6, 9),(6, 1),(10, 2),(8, 4),(7, 10),(4, 0),(7, 7),
  (7, 5),(4, 0),(6, 3),(6, 1),(10, 11),(7, 3),(7, 1),(4, 8)]

def reverseList : List (ℕ × ℕ) := [
  (0, 0),(0, 1),(3, 8),(2, 4),(0, 4),(0, 1),(1, 1),(3, 9),
  (0, 0),(0, 4),(1, 1),(1, 0),(0, 0),(0, 4),(1, 1),(1, 0),
  (9, 11),(6, 1),(10, 11),(6, 3),(6, 3),(9, 6),(6, 1),(10, 4),
  (9, 11),(6, 3),(11, 1),(6, 11),(9, 11),(6, 3),(11, 1),(6, 11),
  (4, 0),(7, 10),(4, 0),(8, 4),(4, 4),(7, 10),(4, 6),(8, 4),
  (4, 0),(8, 4),(4, 6),(5, 0),(4, 0),(8, 4),(4, 6),(5, 0)]

def xList : List ℕ := [
  43,53,21,39,36,23,16,44,
  51,40,48,47,2,59,41,25,
  29,42,58,6,5,12,13,17,
  22,19,63,15,30,4,61,14,
  20,34,24,31,45,54,57,1,
  35,49,9,38,8,62,3,18,
  52]

def yList : List ℕ := [
  60,10,5,47,29,51,44,53,
  20,24,25,19,21,32,6,61,
  7,62,41,0,57,15,39,38,
  13,3,43,11,36,54,18,50,
  17,12,48,42,1,56,23,55,
  33,40,63,9,58,46,34,22,
  59,27,30,4,52,8,31,16,
  28,2,49,37,14]

def leftList : List (Option (Fin 49)) := [
  none,some 39,some 12,some 46,some 29,some 20,some 19,none,
  some 44,some 42,none,none,some 21,some 22,some 31,some 27,
  some 6,some 23,some 47,some 25,some 32,some 2,some 24,some 5,
  some 34,some 15,none,none,none,some 16,some 28,some 35,
  none,none,some 33,some 40,some 4,none,some 43,some 3,
  some 9,some 14,some 17,some 0,some 7,some 36,none,some 11,
  some 10,some 41,none,some 8,some 48,some 1,some 37,none,
  none,some 38,some 18,some 13,none,some 30,some 45,some 26]

def rightList : List (Option (Fin 61)) := [
  some 19,some 36,some 57,some 25,some 51,some 2,some 14,some 16,
  some 53,some 43,some 1,some 27,some 33,some 24,some 60,some 21,
  some 55,some 32,some 30,some 11,some 8,some 12,some 47,some 38,
  some 9,some 10,none,some 49,some 56,some 4,some 50,some 54,
  some 13,some 40,some 46,none,some 28,some 59,some 23,some 22,
  some 41,some 18,some 35,some 26,some 6,none,some 45,some 3,
  some 34,some 58,some 31,some 5,some 52,some 7,some 29,some 39,
  some 37,some 20,some 44,some 48,some 0,some 15,some 17,some 42]

def outer : Grid I I where
  r u := rOuter.getD u.val 0
  c v := cOuter.getD v.val 0
  x i := i.castSucc
  y j := j.castSucc
  rx := by decide
  cy := by decide

def inner : Grid Site Site where
  r u := rInner.getD (siteNum u) 0
  c v := cInner.getD (siteNum v) 0
  x i := site (rowCenters.getD i.val 0)
  y j := site (colCenters.getD j.val 0)
  rx := by decide
  cy := by decide

def active : Mask Site Site := outer.pass Phase3Gap.full

instance (u v : Site) : Decidable (active u v) := by
  unfold active Grid.pass Phase3Gap.full
  infer_instance

def live : Mask Slot Slot := inner.pass active

instance (u v : Slot) : Decidable (live u v) := by
  unfold live Grid.pass
  infer_instance

def viaSites (p : ℕ × ℕ) : Site × Site := (site p.1, site p.2)

def across (u : Site) (j : J) :=
  viaSites (acrossList.getD (3*siteNum u+j.val) (0,0))
def reverse (i : J) (v : Site) :=
  viaSites (reverseList.getD (16*i.val+siteNum v) (0,0))

theorem lo : ∀ (a b : I) (j : J),
    inner.via active (a,b) (inner.y j) (across (a,b) j) := by decide +kernel

theorem hi : ∀ (i : J) (a b : I),
    inner.via active (inner.x i) (a,b) (reverse i (a,b)) := by decide +kernel

theorem paths : inner.Covers (inner.indirect active) :=
  Grid.routing across reverse (fun u j => lo u.1 u.2 j) (fun i v => hi i v.1 v.2)

def x (i : Fin 49) := slot (xList.getD i.val 0)
def y (j : Fin 61) := slot (yList.getD j.val 0)
def left (u : Slot) := leftList.getD (slotNum u) none
def right (v : Slot) := rightList.getD (slotNum v) none

theorem first : ∀ i, left (x i) = some i := by decide +kernel
theorem last : ∀ j, right (y j) = some j := by decide +kernel

theorem layout : ∀ z ∈ (Pack.sheet scheme).pairs, live (x z.1) (y z.2) := by
  have h : (Pack.sheet scheme).pairs.all (fun z => decide (live (x z.1) (y z.2))) = true :=
    by decide +kernel
  exact fun z hz => of_decide_eq_true ((List.all_eq_true.mp h) z hz)

theorem fits_left : fits left 55 := by decide +kernel

#print axioms fits_left
#print axioms first
#print axioms last
#print axioms paths
#print axioms layout
end MIPStar.Connes.Phase3Wing.Nest
