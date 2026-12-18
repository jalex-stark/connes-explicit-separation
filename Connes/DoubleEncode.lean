module

public import Connes.DoublePlacement
public import Connes.DuoEncode

@[expose] public section
/-! DOUBLE §5. Two consecutive interval lookups. At empty
slots there is just one filler instead of four possible answers. -/
namespace MIPStar.Connes.Double
open Square
open Duo (Site offset below width which symbol)
variable {α : Type} {l : ℕ} (a : Slot → Option α)

def space (u : Site) (i : I) := if (a (u,i)).isSome then 4 else 1
def spans (x : J) (i : I) := width (space a (x,i))
def fits (l : ℕ) := ∀ x, width (spans a x) ≤ l
instance (l : ℕ) : Decidable (fits a l) := by unfold fits; infer_instance

def digit (u : Slot) (i : I) : I := if (a u).isSome then i else 0

theorem enough (u : Site) (i b : I) : (digit a (u,i) b).val < space a u i := by
  simp only [digit,space]
  split
  · exact b.isLt
  · decide

def save (u : Site) (t : Letter) := offset (space a u) t.1 + (digit a (u,t.1) t.2).val

theorem less (x : J) (i : I) (t : Letter) : save a (x,i) t < spans a x i :=
  (below _ t.1 (enough a (x,i) t.1 t.2)).1

def send (h : fits a l) (x : J) (t : Reply) : Fin l :=
  ⟨offset (spans a x) t.1 + save a (x,t.1) t.2,
    (below _ _ (less a x t.1 t.2)).1.trans_le (h x)⟩

def unpack (u : Site) (v : ℕ) : Letter :=
  let b := which (space a u) v
  (b,symbol (v - offset (space a u) b))

def recv (l : ℕ) : Readout l := fun x v =>
  let b := which (spans a x) v.val
  (b,unpack a (x,b) (v.val - offset (spans a x) b))

theorem visible (h : fits a l) (x : J) (i b z : I) :
    recv a l x (send a h x (i,b,z)) = (i,b,digit a ((x,i),b) z) := by
  have e := (below _ _ (less a x i (b,z))).2
  have f := (below _ _ (enough a (x,i) b z)).2
  simp only [recv,send,e,Nat.add_sub_cancel_left]
  simp only [unpack,save,f,Nat.add_sub_cancel_left]
  exact congrArg (fun d => (i,b,d)) (Duo.sym_eq (digit a ((x,i),b) z) (Nat.mod_eq_of_lt (Fin.isLt _)))

#print axioms visible
end MIPStar.Connes.Double
