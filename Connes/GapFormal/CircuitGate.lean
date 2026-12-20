import Connes.GapFormal.CircuitCell

/-! costcircuit.tex. Two equations can force one new cell. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}

/-- Use two determining equations to force a single new value (sec:packing). -/
theorem gate (h : Seen a f) (k : Seen a g) {p q : F → F} (u : Unary p) (v : Unary q)
    (w : X → F) (eqn : ∀ x z, p z = f x ∧ q z = g x ↔ z = w x) :
    Can a 1 (fun b => Stored b w) := by
  obtain ⟨r,hr,er⟩ := h
  obtain ⟨s,hs,es⟩ := k
  let t : Rules F (a.I ⊕ Unit) Unit := {
    err := fun _ i z => if i = 0 then p (z (.inr ())) - r (z ∘ Sum.inl)
      else q (z (.inr ())) - s (z ∘ Sum.inl)
    safe := by
      intro _ i
      by_cases e : i = 0
      · simp only [e,if_true]
        exact (u _).sub (hr.reindex _)
      · simp only [if_neg e]
        exact (v _).sub (hs.reindex _) }
  refine ⟨single w,⟨t,?_⟩,by simp [Bank.count,single],fun b _ hb =>
    Stored.mono (a:=single w) ⟨(),fun _ => rfl⟩ hb⟩
  intro x z l
  have e : t.Holds z ↔ p (z (.inr ())) = f x ∧ q (z (.inr ())) = g x := by
    simp only [Rules.Holds,t,l,er,es]
    constructor
    · exact fun k => ⟨sub_eq_zero.mp (k () 0),sub_eq_zero.mp (k () 1)⟩
    · rintro ⟨h,k⟩ _ i
      rw [h,k,sub_self,sub_self,ite_self]
  rw [e,eqn]
  exact ⟨fun h => funext fun _ => h,fun h => congrFun h ()⟩

/-- Store an available expression in one additional cell (sec:packing). -/
lemma Seen.store (h : Seen a f) : Can a 1 (fun b => Stored b f) :=
  gate h h (p:=id) (q:=id) (fun i => Formula.entry i) (fun i => Formula.entry i) f
    (fun _ _ => and_self_iff)

#print axioms gate
#print axioms Seen.store
end MIPStar.GapFormal.ScalePrice.Circuit
