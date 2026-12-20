import Connes.Dinur.BridgePath.Geometry
import Mathlib.Algebra.BigOperators.Fin

/-! The four symmetric GF(4) trace matrices, represented by two bits.
Use basis 1,ω with ω²=ω+1. The polar matrix for τ=a+bω has rows
(b,a+b) and (a+b,a). -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath

abbrev Four := Bool × Bool

namespace Four

def O : Four := (false,false)
def E : Four := (true,false)
def F : Four := (false,true)
def G : Four := (true,true)
def plus (x y : Four) : Four := (x.1 ^^ y.1, x.2 ^^ y.2)
def dot (x y : Four) : Bool := (x.1 && y.1) ^^ (x.2 && y.2)
def twist (t x : Four) : Four :=
  (dot (t.2, t.1 ^^ t.2) x, dot (t.1 ^^ t.2, t.1) x)

theorem symmetric : ∀ t x y : Four, dot x (twist t y) = dot y (twist t x) := by
  decide +kernel

theorem linear : ∀ t x y : Four, twist t (plus x y) = plus (twist t x) (twist t y) := by
  decide +kernel

theorem plus_comm : ∀ x y : Four, plus x y = plus y x := by decide +kernel
theorem plus_cancel : ∀ x y : Four, plus x (plus x y) = y := by decide +kernel
theorem plus_mix : ∀ x y z t : Four, plus (plus x y) (plus z t) = plus (plus x z) (plus y t) := by
  decide +kernel

/-- Solve twist t x = y for t whenever x is nonzero. -/
def solve (x y : Four) : Four :=
  if x.1 && x.2 then y else
    if x.1 then (y.1 ^^ y.2, y.1) else (y.2, y.1 ^^ y.2)

theorem twist_solve : ∀ x y : Four, x ≠ O → twist (solve x y) x = y := by decide +kernel
theorem solve_twist : ∀ x t : Four, x ≠ O → solve x (twist t x) = t := by decide +kernel

abbrev NZ := {x : Four // x ≠ O}

def fromFin : Fin 3 ≃ NZ where
  toFun i := if i = 0 then ⟨E, by decide⟩ else if i = 1 then ⟨F, by decide⟩ else ⟨G, by decide⟩
  invFun x := if x.val = E then 0 else if x.val = F then 1 else 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨x,y⟩,hx⟩
    cases x <;> cases y
    · exact (hx rfl).elim
    all_goals rfl

theorem card : Fintype.card Four = 4 := by decide
theorem card_nz : Fintype.card NZ = 3 := by rw [← Fintype.card_congr fromFin, Fintype.card_fin]

theorem sum_nz (f : Four → ℝ) :
    (∑ q : NZ, unif q * f q) = (f E + f F + f G)/3 := by
  rw [← fromFin.sum_comp, Fin.sum_univ_three]
  simp only [unif, card_nz, Nat.cast_ofNat]
  change (3 : ℝ)⁻¹ * f E + 3⁻¹ * f F + 3⁻¹ * f G = _
  ring

end Four

#print axioms Four.symmetric
#print axioms Four.twist_solve
#print axioms Four.solve_twist
end MIPStar.Connes.Dinur.BridgePath
