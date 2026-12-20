import Connes.GapFormal.CircuitInput

/-! costpacked.tex. A word of n fields represented by any linear coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {m n : ℕ} {A B : Type} [Fintype F] [Fintype A] [AddCommGroup A] [Module F A]
    {a : Bank F X} {u : X → A}

/-- Choose linear coordinates using an exact field width (sec:packed). -/
def coords (h : Width F A n) : A ≃ₗ[F] (Fin n → F) := by
  have w : Module.finrank F A = n := by
    have k := Fintype.card_congr (Module.finBasis F A).equivFun.toEquiv
    rw [Fintype.card_fun,Fintype.card_fin] at k
    exact Nat.pow_right_injective (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
      (k.symm.trans h)
  exact (Module.finBasisOfFinrankEq F A w).equivFun

namespace Input

/-- Lay out the input in the chosen field coordinates (sec:packed). -/
def fields (h : Width F A n) : Input F A n where
  bank := ⟨Fin n,coords h⟩
  legal := Legal.free (coords h).surjective
  count := (Fintype.card_fin n).le

/-- Recover vector observations from the coordinate layout (sec:packed). -/
lemma view (h : Width F A n) (k : (fields h).Has a u) : View a u := by
  have z : View a (fun x => coords h (u x)) :=
    (View.bank ((fields h).bank.pull u)).mono k
  exact (z.linear (coords h).symm.toLinearMap).congr fun _ => (coords h).symm_apply_apply _

omit [Fintype F] in
/-- Access a physical field coordinate as a stored value (sec:packed). -/
lemma stored [Fintype I] {v : X → I → F} (k : (free I).Has a v) (i : I) :
    Stored a (fun x => v x i) :=
  Stored.mono (a:=((free I).bank.pull v)) ⟨i,fun _ => rfl⟩ k
end Input
#print axioms coords
#print axioms Input.view
end MIPStar.GapFormal.ScalePrice.Circuit
