import Connes.Phase3Wing.PlumCode
import Connes.Phase3Wing.PlumData

/-! A routing certificate for all 183 pairs and all 96 needed paths of
length three. Each payload question has a unique slot. -/
namespace MIPStar.Connes.Phase3Wing.PlumGrid
open Square Phase3Gap Plum
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def site (n : ℕ) : Site := (Duo.symbol (n/4),Duo.symbol n)
def siteNum (s : Site) := 4*s.1.val+s.2.val
def slot (n : ℕ) : Slot := (site (n/4),Duo.symbol n)
def slotNum (s : Slot) := 4*siteNum s.1+s.2.val

def rOuter : List J := [
  0,1,2,2]

def cOuter : List J := [
  0,1,2,2]

def rInner : List J := [
  0,0,0,0,2,2,1,2,
  2,1,1,1,2,1,1,1]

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
  (10, 2),(6, 9),(6, 1),(10, 2),(7, 3),(7, 10),(4, 0),(6, 3),
  (6, 6),(10, 8),(6, 4),(6, 1),(10, 2),(6, 9),(6, 1),(10, 2)]

def reverseList : List (ℕ × ℕ) := [
  (0, 0),(0, 1),(3, 8),(2, 4),(0, 4),(0, 1),(1, 1),(3, 9),
  (0, 0),(0, 4),(1, 1),(1, 0),(0, 0),(0, 4),(1, 1),(1, 0),
  (9, 11),(6, 1),(10, 11),(6, 3),(6, 3),(9, 6),(6, 1),(10, 4),
  (9, 11),(6, 3),(11, 1),(6, 11),(9, 11),(6, 3),(11, 1),(6, 11),
  (4, 0),(7, 10),(4, 0),(8, 4),(4, 4),(7, 10),(4, 6),(8, 4),
  (4, 0),(8, 4),(4, 6),(5, 0),(4, 0),(8, 4),(4, 6),(5, 0)]

def xList : List ℕ := [
  25,57,58,42,8,63,55,5,
  15,53,18,39,61,48,44,60,
  12,51,30,34,17,47,2,3,
  41,62,33,0,19,10,20,35,
  7,4,11,46,1,31,56,36,
  27,22,45,50,23,24,26,32,
  21]

def yList : List ℕ := [
  61,27,36,30,41,38,35,5,
  7,32,6,0,31,37,59,56,
  26,14,53,19,10,29,58,60,
  40,51,16,33,3,28,4,34,
  15,57,20,11,18,54,46,47,
  39,43,42,50,55,9,24,17,
  25,62,22,63,45,21,13,1,
  52,8,48,12]

def leftList : List (Option (Fin 49)) := [
  some 27,some 36,some 22,some 23,some 33,some 7,none,some 32,
  some 4,none,some 29,some 34,some 16,none,none,some 8,
  none,some 20,some 10,some 28,some 30,some 48,some 41,some 44,
  some 45,some 0,some 46,some 40,none,none,some 18,some 37,
  some 47,some 26,some 19,some 31,some 39,none,none,some 11,
  none,some 24,some 3,none,some 14,some 42,some 35,some 21,
  some 13,none,some 43,some 17,none,some 9,none,some 6,
  some 38,some 1,some 2,none,some 15,some 12,some 25,some 5]

def rightList : List (Option (Fin 60)) := [
  some 11,some 55,none,some 28,some 30,some 7,some 10,some 8,
  some 57,some 45,some 20,some 35,some 59,some 54,some 17,some 32,
  some 26,some 47,some 36,some 19,some 34,some 53,some 50,none,
  some 46,some 48,some 16,some 1,some 29,some 21,some 3,some 12,
  some 9,some 27,some 31,some 6,some 2,some 13,some 5,some 40,
  some 24,some 4,some 42,some 41,none,some 52,some 38,some 39,
  some 58,none,some 43,some 25,some 56,some 18,some 37,some 44,
  some 15,some 33,some 22,some 14,some 23,some 0,some 49,some 51]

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
def y (j : Fin 60) := slot (yList.getD j.val 0)
def left (u : Slot) := leftList.getD (slotNum u) none
def right (v : Slot) := rightList.getD (slotNum v) none

theorem first : ∀ i, left (x i) = some i := by decide +kernel
theorem last : ∀ j, right (y j) = some j := by decide +kernel

theorem layout : ∀ z ∈ (Pack.sheet scheme).pairs, live (x z.1) (y z.2) := by
  have h : (Pack.sheet scheme).pairs.all (fun z => decide (live (x z.1) (y z.2))) = true :=
    by decide +kernel
  exact fun z hz => of_decide_eq_true ((List.all_eq_true.mp h) z hz)

theorem fits_left : fits (alice left) 54 := by decide +kernel
theorem fits_right : fits (bob right) 31 := by decide +kernel

#print axioms fits_left
#print axioms fits_right
#print axioms first
#print axioms last
#print axioms paths
#print axioms layout
end MIPStar.Connes.Phase3Wing.PlumGrid
