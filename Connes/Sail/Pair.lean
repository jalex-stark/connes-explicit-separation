module

public import Connes.CrestExact

@[expose] public section
/-! Left and inverse-right translations on the original group.
Inversion interchanges the two translations. Restrict to the centralizer
of the original sign in the permutation group. -/
namespace MIPStar.Connes.Sail

noncomputable section

structure Sign (G : Type) [Group G] where
  j : G
  nontrivial : j ≠ 1
  involution : j*j = 1
  central : ∀ a, j*a = a*j

variable {G : Type} [Group G]

def translation (p : G × G) : Equiv.Perm G where
  toFun x := p.1 * x * p.2⁻¹
  invFun x := p.1⁻¹ * x * p.2
  left_inv x := by group
  right_inv x := by group

theorem translation_apply (p : G × G) (x : G) :
    translation p x = p.1 * x * p.2⁻¹ := rfl

def reverse : Equiv.Perm G where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv

theorem reverse_apply (x : G) : reverse x = x⁻¹ := rfl

namespace Sign

variable (s : Sign G)

def label : Equiv.Perm G := translation (s.j,1)

theorem label_apply (x : G) : s.label x = s.j*x := by
  simp [label,translation_apply]

def ambient := Subgroup.centralizer ({s.label} : Set (Equiv.Perm G))

def pair : G × G →* s.ambient where
  toFun p := ⟨translation p,by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply,label_apply,translation_apply]
    rw [← mul_assoc p.1,s.central p.1 |>.symm]
    simp only [mul_assoc]⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change translation (1 : G × G) x = x
    simp [translation_apply]
  map_mul' p q := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change translation (p*q) x = translation p (translation q x)
    simp [translation_apply,mul_assoc]

def turn : s.ambient :=
  ⟨reverse,by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Equiv.ext
    intro x
    have e : s.j⁻¹ = s.j := inv_eq_of_mul_eq_one_right s.involution
    simp only [Equiv.Perm.mul_apply,label_apply,reverse_apply,mul_inv_rev,e,s.central]⟩

theorem twice : s.turn * s.turn = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact inv_inv x

theorem swap (p : G × G) :
    s.turn * s.pair p * s.turn⁻¹ = s.pair (p.2,p.1) := by
  rw [inv_eq_of_mul_eq_one_right s.twice]
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (translation p x⁻¹)⁻¹ = translation (p.2,p.1) x
  simp [translation_apply,mul_assoc]

def image : Sign s.ambient where
  j := s.pair (s.j,1)
  nontrivial := by
    intro h
    have e := congrArg (fun z : s.ambient => z.val 1) h
    change s.label 1 = 1 at e
    exact s.nontrivial (by simpa [label_apply] using e)
  involution := by
    rw [← map_mul,show (s.j,(1:G)) * (s.j,1) = (1:G × G) by
      exact Prod.ext s.involution (one_mul _),map_one]
  central z := Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp z.prop).symm

end Sign
end
end MIPStar.Connes.Sail
