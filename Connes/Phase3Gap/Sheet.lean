import Connes.Phase3Gap.Cyclic
import Connes.Phase3Gap.Prices

/-! Lift the four cyclic conclusions, once along a two-sheeted
reflection and once diagonally over the three sheets of the lamp. -/
namespace MIPStar.Connes.Phase3Gap.Cyclic
open Square Crest
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 1600000

section
open Arch
def diag (x : U d) := pulse 0 ![x,x]
def swap (x y : U d) := pulse 1 ![x,y]

theorem twice {f : Phase → U d} (p : 0 ≤ η)
    (h : ∀ i, Bound Z η 48 (f i) 1) :
    Bound (state Z) (2*η) 48 (pulse 0 f) 1 := by
  rw [← pulse_one]
  apply (pulse_at (η:=48*η) (f:=f) (g:=fun _ => 1) (Z:=Z)
    (by positivity) (fun i => by simpa [Bound] using h i)).mono
  push_cast
  linarith only [p]

theorem double {a r i z w : U d} (p : 0 ≤ η)
    (u : Core (Bound Z η 48) z a r i)
    (v : Core (Bound Z η 48) w a r i) :
    Core (Bound (state Z) (2*η) 48) (swap z w) (diag a) (diag r) (diag i) := by
  constructor
  · simp only [swap,diag,pulse_inv,pulse_mul]
    apply twice p
    intro b
    fin_cases b
    · exact u.lamp_a
    · exact v.lamp_a
  · simp only [swap,diag,pulse_inv,pulse_mul]
    apply twice p
    intro b
    fin_cases b
    · exact u.lamp_r
    · exact v.lamp_r
  · simp only [diag,pulse_inv,pulse_mul]
    apply twice p
    intro b
    fin_cases b <;> exact u.rot
  · simp only [diag,pulse_mul]
    apply twice p
    intro b
    fin_cases b <;> exact u.ord
end

section
open Narrow

theorem repeat_three {a : U d} (p : 0 ≤ η)
    (h : Bound Z η 48 a 1) : Bound (state Z) (2*η) 48 (still a) 1 := by
  rw [still,← pulse_one]
  apply (pulse_at (η:=48*η) (f:=fun _ => a) (g:=fun _ => 1) (Z:=Z)
    (by positivity) (fun _ => by simpa [Bound] using h)).mono
  push_cast
  linarith only [p]

theorem triple {a r i z : U d} (p : 0 ≤ η)
    (u : Core (Bound Z η 48) z a r i) :
    Core (Bound (state Z) (2*η) 48) (still z) (still a) (still r) (still i) := by
  constructor
  · simp only [still_inv,still_mul]
    exact repeat_three p u.lamp_a
  · simp only [still_inv,still_mul]
    exact repeat_three p u.lamp_r
  · simp only [still_inv,still_mul]
    exact repeat_three p u.rot
  · simp only [still_mul]
    exact repeat_three p u.ord
end

def fine (η : ℝ) := 2*(2*(64*η))
abbrev Lift (X : Fin 48 → U d) := Narrow.tripleX (Arch.reflect X)
abbrev State (Z : Rect d k) := Narrow.state (Arch.state Z)
abbrev TestCore (Z : Rect d k) (η : ℝ) (X : Fin 24 → U d) :=
  Core (Bound Z η 48) (X 10) (X 0) (X 1) (X 18)

variable {X : Fin 20 → U d} {Y : Fin 20 → U k}
  (m : ∀ i, Step η Z Z (X i) (Y i)) (p : 0 ≤ η)
include m p

theorem braid (h : Braid.Rows (Bound Z η 48) X (-1)) :
    TestCore (State Z) (fine η) (Lift (Braid.restore X)) := by
  have u := both (fun i => moves (m i)) ⟨h.c3,h.c7,h.c8,h.c9,h.c10⟩ p
  exact triple (by positivity) (double (by positivity) u.1 u.2)

theorem saber (h : BlockBias.Saber.Full (Bound Z η 48) X (-1)) :
    TestCore (State Z) (fine η) (Lift (BlockBias.Saber.restore X)) := by
  have u := both (fun i => moves (m i)) ⟨h.c3,h.c7,h.c8,h.c9,h.c10⟩ p
  exact triple (by positivity) (double (by positivity) u.1 u.2)

#print axioms braid
#print axioms saber
end
end MIPStar.Connes.Phase3Gap.Cyclic
