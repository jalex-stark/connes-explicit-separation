import Connes.GapFormal.SlotLocal
import Connes.GapFormal.SyncSwap

/-! costfirst.tex. The two orientations of old records on the same state. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)

/-- The typed addresses seen by a comparison (sec:intermediate). -/
def Compatible (x y : Typed F) (a b : Record F) : Prop :=
  (x = y → a = b) ∧
  (x.1 = false → y.1 = true → (original e).V x.2 y.2 a b = true) ∧
  (x.1 = true → y.1 = false → (original e).V y.2 x.2 b a = true)

omit [CharP F 2] in
/-- Old witnesses synchronize repeated addresses and pass every cross-type question
(sec:intermediate). -/
theorem typed :
    ∃ (Z D : Type) (_ : Fintype D) (S : Synchronous Z D) (l : Typed F → Z)
      (f : Typed F → D → Record F),
    ∀ x y a b, S.corr (l x) (l y) a b ≠ 0 → Compatible e x y (f x a) (f y b) := by
  obtain ⟨Z,D,_,S,l,h,f,g,win⟩ := perfect e
  let u (x : Typed F) := if x.1 then h x.2 else l x.2
  let v (x : Typed F) := if x.1 then g x.2 else f x.2
  refine ⟨Z,D,_,S,u,v,?_⟩
  intro x y a b ha
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact congrArg (v x) (S.agree _ _ _ ha)
  · intro hx hy
    simp only [u,v,hx,hy,Bool.false_eq_true,ite_true,ite_false] at ha ⊢
    exact win _ _ _ _ ha
  · intro hx hy
    rw [S.symmetric] at ha
    simp only [u,v,hx,hy,Bool.false_eq_true,ite_true,ite_false] at ha ⊢
    exact win _ _ _ _ ha

/-- Compatible records give equal initial claims in opposite script orientations
(sec:intermediate). -/
lemma match_script (q : Fintype.card F = 2^18) (z : Geo F) (o : Bool)
    (a b : Record F) (h : Compatible e (place z o) (place z (!o)) a b) :
    Arc.init (script r e c o z a) = Arc.init (script r e c (!o) z b) := by
  rw [start,start]
  cases o
  · exact First.same r e c z.1 q (h.2.1 rfl rfl) z.2.1
  · exact (First.same r e c z.1 q (h.2.2 rfl rfl) z.2.1).symm

#print axioms typed
#print axioms match_script
end MIPStar.GapFormal.ScalePrice.First.Slot
