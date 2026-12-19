import Connes.Phase3Gap.Bridge
import Connes.DuoEncode

/-! A single offset decoder for both parties in a two-layer scheme.
Unoccupied slots require one symbol. The left payload at 45 has
only three distinguishable replies. -/
namespace MIPStar.Connes.Phase3Wing.PlumGrid
open Square
open Duo (offset below width which)

abbrev Site := I × I
abbrev Slot := Site × I
abbrev Reply (n : ℕ) := I × I × Fin n
abbrev ReplyA := Reply 4
abbrev ReplyB := Reply 2

structure Alphabet (n : ℕ) where
  space : Slot → ℕ
  digit : Slot → Fin n → Fin n
  fits : ∀ s p, (digit s p).val < space s

def contract (x : Fin 49) (i : I) := if x = 45 ∧ i = 3 then (2:I) else i

def alice (a : Slot → Option (Fin 49)) : Alphabet 4 where
  space s := match a s with
    | none => 1
    | some x => if x = 45 then 3 else 4
  digit s i := match a s with
    | none => 0
    | some x => contract x i
  fits s i := by
    cases a s with
    | none => exact Nat.zero_lt_one
    | some x =>
      by_cases h : x = 45
      · subst x
        fin_cases i <;> decide
      · simp [h,contract]

def bob (a : Slot → Option (Fin 60)) : Alphabet 2 where
  space s := if (a s).isSome then 2 else 1
  digit s i := if (a s).isSome then i else 0
  fits s i := by
    split
    · exact i.isLt
    · decide

variable {n l : ℕ} [NeZero n] (a : Alphabet n)

def spans (x : I) (i : I) := width (fun p => a.space ((x,i),p))
def fits (l : ℕ) := ∀ x, width (spans a x) ≤ l
instance (l : ℕ) : Decidable (fits a l) := by unfold fits; infer_instance

def save (u : Site) (t : I × Fin n) :=
  offset (fun p => a.space (u,p)) t.1 + (a.digit (u,t.1) t.2).val

omit [NeZero n] in
theorem less (x : I) (i : I) (t : I × Fin n) : save a (x,i) t < spans a x i :=
  (below (fun p => a.space ((x,i),p)) t.1 (a.fits ((x,i),t.1) t.2)).1

def send (h : fits a l) (x : I) (t : Reply n) : Fin l :=
  ⟨offset (spans a x) t.1 + save a (x,t.1) t.2,
    (below _ _ (less a x t.1 t.2)).1.trans_le (h x)⟩

def unpack (u : Site) (v : ℕ) : I × Fin n :=
  let b := which (fun p => a.space (u,p)) v
  (b,⟨(v - offset (fun p => a.space (u,p)) b)%n,Nat.mod_lt _ (NeZero.pos n)⟩)

def recv (l : ℕ) (x : I) (v : Fin l) : Reply n :=
  let b := which (spans a x) v.val
  (b,unpack a (x,b) (v.val - offset (spans a x) b))

theorem visible (h : fits a l) (x i b : I) (z : Fin n) :
    recv a l x (send a h x (i,b,z)) = (i,b,a.digit ((x,i),b) z) := by
  have e := (below _ _ (less a x i (b,z))).2
  have f := (below (fun p => a.space ((x,i),p)) b (a.fits ((x,i),b) z)).2
  simp only [recv,send,e,Nat.add_sub_cancel_left]
  simp only [unpack,save,f,Nat.add_sub_cancel_left]
  exact congrArg (fun d => (i,b,d)) (Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _)))

#print axioms visible
end MIPStar.Connes.Phase3Wing.PlumGrid
