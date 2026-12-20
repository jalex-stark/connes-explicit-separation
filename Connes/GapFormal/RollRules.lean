import Connes.GapFormal.FirstPast

/-! costtranscript.tex prop:correction. The information used from the intermediate sum-check. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))


/-- The 153 sum-check stages (prop:correction). -/
abbrev Step := Fin 153
/-- The 154 nodes including the initial and terminal claims (prop:correction). -/
abbrev Node := Fin 154
/-- Challenge point and polynomial hash key (prop:correction). -/
abbrev Packet (F : Type) := Wide.V F × Report F
/-- Node claims together with a hash response for each stage (prop:correction). -/
abbrev Chain (F : Type) := (Node → F) × (Step → F)
/-- Two adjacent claims and the accompanying hash value (prop:correction). -/
abbrev Triple (F : Type) := (F × F) × F

/-- Sum a univariate function over the four legal grid values (prop:correction). -/
def checksum (E : Fin 4 ↪ F) (f : F → F) := ∑ i, f (E i)
/-- Read the adjacent claims and hash from one transcript (prop:correction). -/
def triple (j : Step) (a : Chain F) : Triple F := ((a.1 j.castSucc,a.1 j.succ),a.2 j)
/-- Evaluate the two claims and secret linear hash of a coefficient report (prop:correction). -/
def supply (E : Fin 4 ↪ F) (t : F) (k v : Report F) : Triple F :=
  ((checksum E (fun t => evalAt (n:=68) t v),evalAt (n:=68) t v),Power.linear k v)

/-- Partial sums and degree properties needed to check transcript corrections (prop:correction). -/
structure Rules (F G : Type) [Field F] [Fintype F] where
  alphabet : Fin 4 ↪ F
  ok : G → Bool
  y : Wide.V F → Node → G → F
  poly : Step → Wide.V F → G → F → F
  input : ∀ j z g, y z j.castSucc g = checksum alphabet (poly j z g)
  output : ∀ j z g, y z j.succ g = poly j z g (z j)
  same : ∀ j z t g, poly j (Function.update z j t) g = poly j z g
  degree : ∀ j z g, Degree 1839 (poly j z g)
  hide : ∀ j g, (∃ z, ¬Degree 68 (poly j z g)) →
    (Draw.uniform (Wide.V F)).E (fun z => if Degree 68 (poly j z g) then 1 else 0) ≤ 9/1000

omit [Fintype F] [Field F] in
/-- Changing the current challenge leaves its prefix unchanged (prop:correction). -/
lemma past_update (j : Step) (z : Wide.V F) (t : F) :
    past j (Function.update z j t) = past j z := by
  funext i
  exact Function.update_of_ne (show (⟨i.val,lt_trans i.isLt j.isLt⟩ : Step) ≠ j by
    exact fun k => (Nat.ne_of_lt i.isLt) (congrArg Fin.val k)) t z

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F)
  (c : Check) (d : Bool) (p : First.Pair F) (w : First.Weight F)

/-- Instantiate the transcript rules with the decoded payload and actual grid sums
(prop:correction). -/
def rules (q : Fintype.card F = 2^18) : Rules F (Wide.Outcome F) where
  alphabet := r.sym
  ok := Option.isSome
  y z i l := truth r e c d p w l z i
  poly j z l := slice r e c d p w l j z
  input j z l := prior r.sym j z (polyH r e c d p w l)
  output j z l := current r.sym j z (polyH r e c d p w l)
  same j z t l := by simp only [slice,past_update]
  degree j z l := degree j r e c d p w l z
  hide j l := hidden j r e c d p w l q

#print axioms rules
end MIPStar.GapFormal.ScalePrice.First.Stage
