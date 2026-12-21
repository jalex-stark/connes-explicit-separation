import Connes.Phase3Obstruction.OrientedResidual

/-! Adapt the five-coordinate sum of FlexGap. The three flat pairs
have clean commuting witnesses, including the last pair through
the near rotation of order three as in ResiduePairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
open Skew (diagonal)
open Weighted Finset
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

def Flat (δ : ℝ) (x y : UnitaryMatrix d) :=
  ∃ a b, Clean δ a b ∧ Near δ (ck a b) 1 ∧ Near (2*δ) x a ∧ Near (2*δ) y b

theorem targets {a b c r : UnitaryMatrix d} (cy : Near δ (r^3) 1)
    (cd : Near δ (ck c (ad r c)) 1) (oc : Near δ (c^19) 1)
    (i j : Fin 5) (hi : 2 ≤ i.val) (hj : i.val < j.val) :
    Flat δ (![a,b,c,ad r c,ad r⁻¹ c] i) (![a,b,c,ad r c,ad r⁻¹ c] j) := by
  have od := oc.conj r
  have oe := oc.conj r⁻¹
  rw [ad_pow,ad_one] at od oe
  have ce := cd.conjugate_one r⁻¹
  rw [ad_cancel'] at ce
  have e (t : UnitaryMatrix d) := (Near.refl t).mono (show 0 ≤ 2*δ by linarith only [cy.pos])
  have tr : (i=2 ∧ j=3) ∨ (i=2 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
  rcases tr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,⟨oc,od,Or.inr cd⟩,cd,e _,e _⟩
  · exact ⟨_,_,⟨oc,oe,Or.inr ce.swap⟩,ce.swap,e _,e _⟩
  · have p : Clean δ c (ad r c) := ⟨oc,od,Or.inr cd⟩
    exact ⟨_,_,p.conj r,cd.conjugate_one r,e _,(ad_twice cy c).symm⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

variable {d : ℕ} [NeZero d] {δ : ℝ}

end
end MIPStar.Connes.Phase3Obstruction.Oriented
