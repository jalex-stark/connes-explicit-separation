module

public import Connes.ShardRules
public import Connes.DoubleEncode

@[expose] public section
/-! SHARD §3. Singleton fillers, two-way signs and four-way
reports occupy consecutive intervals in the same alphabet. -/
namespace MIPStar.Connes.Shard.Sheet
open Square
open Double (Slot Letter Reply Readout)
open Duo (Site offset below width which symbol)
variable {n m l : ℕ} (s : Sheet n m)

def span (j : Option J) := if j.isSome then 2 else 4
def choose (j : Option J) (i : I) : I :=
  if i = 0 then 0 else if j = some 0 then 2 else if j.isSome then 1 else i

theorem keep : ∀ j i, clip j (choose j (clip j i)) = clip j i := by decide
theorem within : ∀ j i, (clip j i).val < span j := by decide

def space (u : Site) (i : I) :=
  if (s.p.left (u,i)).isSome then span (s.part (u,i)) else 1

def spans (x : J) (i : I) := width (s.space (x,i))
def fits (l : ℕ) := ∀ x, width (s.spans x) ≤ l
instance (l : ℕ) : Decidable (s.fits l) := by unfold fits; infer_instance

def digit (u : Slot) (i : I) : I := if (s.p.left u).isSome then s.read u i else 0

theorem enough (u : Site) (i b : I) : (s.digit (u,i) b).val < s.space u i := by
  simp only [digit,space]
  split
  · exact within _ _
  · decide

def save (u : Site) (t : Letter) := offset (s.space u) t.1 + (s.digit (u,t.1) t.2).val

theorem less (x : J) (i : I) (t : Letter) : s.save (x,i) t < s.spans x i :=
  (below _ t.1 (s.enough (x,i) t.1 t.2)).1

def send (h : s.fits l) (x : J) (t : Reply) : Fin l :=
  ⟨offset (s.spans x) t.1 + s.save (x,t.1) t.2,
    (below _ _ (s.less x t.1 t.2)).1.trans_le (h x)⟩

def unpack (u : Site) (v : ℕ) : Letter :=
  let b := which (s.space u) v
  (b,choose (s.part (u,b)) (symbol (v - offset (s.space u) b)))

def recv (l : ℕ) : Readout l := fun x v =>
  let b := which (s.spans x) v.val
  (b,s.unpack (x,b) (v.val - offset (s.spans x) b))

def showAt (u : Slot) (a : I) := choose (s.part u) (s.digit u a)

theorem visible (h : s.fits l) (x : J) (i b z : I) :
    s.recv l x (s.send h x (i,b,z)) = (i,b,s.showAt ((x,i),b) z) := by
  have e := (below _ _ (s.less x i (b,z))).2
  have f := (below _ _ (s.enough (x,i) b z)).2
  have g := Duo.sym_eq (s.digit ((x,i),b) z) (Nat.mod_eq_of_lt (Fin.isLt _))
  simp only [recv,send,e,Nat.add_sub_cancel_left]
  simp only [unpack,save,f,Nat.add_sub_cancel_left,g,showAt]

#print axioms visible
end MIPStar.Connes.Shard.Sheet
