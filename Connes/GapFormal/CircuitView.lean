import Connes.GapFormal.CircuitSeen

/-! costcircuit.tex. Vector expressions and arbitrary linear changes of coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


/-- Every linear observation of the vector has a cubic expression (sec:packing). -/
def View (a : Bank F X) {A : Type} [AddCommGroup A] [Module F A] (u : X → A) :=
  ∀ l : A →ₗ[F] F, Seen a (fun x => l (u x))

variable {a b c : Bank F X} {f g : X → F}
variable {A B C : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    {u v : X → A} {w : X → B}

/-- A scalar expression provides every linear observation of its value (sec:packing). -/
lemma Seen.view (h : Seen a f) : View a f := by
  intro l
  refine (h.scale (l 1)).congr fun x => ?_
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

namespace View

/-- Use the identity observation to recover a scalar expression (sec:packing). -/
lemma seen (h : View a f) : Seen a f := h LinearMap.id

/-- A constant vector is available in every bank (sec:packing). -/
lemma const (u : A) : View a (fun _ => u) := fun _ => Seen.const _

/-- Retain the vector observations in a larger bank (sec:packing). -/
lemma mono (h : View a u) (k : a ≤ b) : View b u := fun l => (h l).mono k

/-- Transport the available observations by pointwise equality (sec:packing). -/
lemma congr (h : View a u) (e : ∀ x, u x = v x) : View a v := funext e ▸ h

/-- Apply any fixed linear map to an available vector (sec:packing). -/
lemma linear (h : View a u) (p : A →ₗ[F] B) : View a (fun x => p (u x)) :=
  fun l => h (l.comp p)

/-- Add vectors without extra cells (sec:packing). -/
lemma add (h : View a u) (k : View a v) : View a (fun x => u x + v x) :=
  fun l => ((h l).add (k l)).congr fun _ => (map_add ..).symm

/-- Subtract vectors without extra cells (sec:packing). -/
lemma sub (h : View a u) (k : View a v) : View a (fun x => u x - v x) :=
  fun l => ((h l).sub (k l)).congr fun _ => (map_sub ..).symm

/-- Read the first component of an available pair (sec:packing). -/
lemma fst {p : X → A × B} (h : View a p) : View a (fun x => (p x).1) :=
  h.linear (LinearMap.fst ..)

/-- Read the second component of an available pair (sec:packing). -/
lemma snd {p : X → A × B} (h : View a p) : View a (fun x => (p x).2) :=
  h.linear (LinearMap.snd ..)

/-- Combine two available vectors into a pair (sec:packing). -/
lemma pair (h : View a u) (k : View a w) : View a (fun x => (u x,w x)) := by
  intro l
  refine ((h (l.comp (LinearMap.inl ..))).add (k (l.comp (LinearMap.inr ..)))).congr ?_
  intro x
  simp only [LinearMap.comp_apply,← map_add,LinearMap.inl_apply,LinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add]

end View
#print axioms Seen.view
#print axioms View.linear
#print axioms View.pair
end MIPStar.GapFormal.ScalePrice.Circuit
