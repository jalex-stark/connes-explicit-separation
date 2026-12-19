import Connes.Braid.FrameTable
import Connes.FocusLinks

/-! A partial row keeps all tests on one axis, and supplies the
other tests when that sign is true. -/
namespace MIPStar.Connes.Phase3Small.Crew
open Square Win
open Braid.Frame (table)
abbrev Gates := Fin 51 → Option J

def keep (g : Gates) (x : Fin 51) (j : J) : Bool :=
  (g x).isNone || g x == some j

def page (g : Gates) : Board 51 31 :=
  { table with slot := fun x t z => if keep g x t then table.slot x t z else none }

def axis (g : Gates) (x : Fin 51) : J := (g x).getD 0
def spare (g : Gates) (x : Fin 51) (y : Fin 31) : Bool := !(keep g x (table.color y))

def visible (g : Gates) (x : Fin 51) (y : Fin 31) (a : I) : Prop :=
  spare g x y = false ∨ sign a (axis g x) = true

def Safe {d k : ℕ} {T : Rect d k} {ε : ℝ} {g : Gates} (s : Attempt (page g) T ε) : Prop :=
  ∀ x y, y ∈ table.choices x → ∀ a b, table.check x y a b = false → visible g x y a →
    size ((s.P x).P a*T*(s.Q y).P b) ≤ ε

def localPage (p : Option J) := page (fun _ => p)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

theorem local_choices (g : Gates) (x : Fin 51) :
    (page g).choices x = (localPage (g x)).choices x := by
  simp only [page,localPage,Board.choices,Board.boxes,Board.one,keep]

theorem passage (g : Gates) (x : Fin 51) (y : Fin 31) (h : y ∈ table.choices x)
    (v : spare g x y = false) :
    y ∈ (page g).choices x ∧ ∀ a b, (page g).check x y a b = table.check x y a b := by
  have e : keep g x (table.color y) = true := by simpa [spare] using v
  constructor
  · have q : ∀ (p : Option J) (x : Fin 51), ∀ y ∈ table.choices x,
        (p.isNone || p == some (table.color y)) = true → y ∈ (localPage p).choices x := by
      decide +kernel
    rw [local_choices]
    exact q _ _ _ h e
  · intro a b
    simp [page,Board.check,e]

def Frame (g : Gates) : Prop := ∀ i, g (table.X i) = none

instance (g : Gates) : Decidable (Frame g) := by unfold Frame; infer_instance

theorem cut_le (g : Gates) (f : Frame g) (x : Fin 51) (y : Fin 31)
    (h : y ∈ (page g).choices x) :
    y ∈ table.choices x ∧ ∀ a b, (page g).check x y a b = table.check x y a b := by
  have q : ∀ (p : Option J) (x : Fin 51), (∀ i, x = table.X i → p = none) →
      ∀ y ∈ (localPage p).choices x,
        y ∈ table.choices x ∧ (p.isNone || p == some (table.color y)) = true := by decide +kernel
  rw [local_choices] at h
  obtain ⟨r,e⟩ := q _ _ (fun i w => by rw [w]; exact f i) _ h
  have w : keep g x (table.color y) = true := e
  exact ⟨r,(passage g x y r (by simp [spare,w])).2⟩

#print axioms passage
#print axioms cut_le
end MIPStar.Connes.Phase3Small.Crew
