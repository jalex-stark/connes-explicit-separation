module

public import Connes.Elementary
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas

@[expose] public section
/-! The Laurent shift model over the field of five elements, realized on
functions on ℤ³ instead of on formal Laurent polynomials. -/
namespace MIPStar.ConnesModel
open ConnesRel

/-- Lattice of exponents. -/
abbrev Z := Vec ℤ
/-- Coefficient functions. -/
abbrev Coeff := Z → ZMod 5
/-- A three-component column. -/
abbrev V := Vec Coeff

/-- Coefficient labels as lattice points. -/
def idx : L → Z
  | .z => (0,0,0)
  | .u => (1,0,0)
  | .v => (0,1,0)
  | .w => (0,0,1)
  | .m => (-1,0,0)
  | .n => (0,-1,0)
  | .p => (0,0,-1)

/-- Translation by a Laurent monomial on coefficient functions. -/
def sh (d : Z) : Coeff →+ Coeff where
  toFun f n := f (n-d)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sh_apply (d : Z) (f : Coeff) (n : Z) : sh d f n = f (n-d) := rfl

theorem sh_comp (d e : Z) : (sh d).comp (sh e) = sh (d+e) := by
  apply AddMonoidHom.ext
  intro f
  funext n
  change f (n-d-e) = f (n-(d+e))
  rw [sub_sub]

theorem sh_char (d : Z) : (5 : ℕ) • sh d = 0 := by
  apply AddMonoidHom.ext
  intro f
  funext n
  change ((5 : ℕ) • sh d) f n = (0 : ZMod 5)
  simp only [AddMonoidHom.nsmul_apply, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Lattice action of a shear. -/
def sigma (r : Pair) : AddAut Z := E r (AddMonoidHom.id ℤ)

/-- Change the exponent coordinates. -/
def sub (e : AddAut Z) (f : Coeff) : Coeff := fun n => f (e⁻¹ n)

/-- Apply a lattice map to the indices of all three functions. -/
def subst (e : AddAut Z) (v : V) : V := (sub e v.1, sub e v.2.1, sub e v.2.2)

theorem sub_id (f : Coeff) : sub 1 f = f := by
  funext n
  simp [sub]

theorem sub_mul (d e : AddAut Z) (f : Coeff) : sub (d*e) f = sub d (sub e f) := by
  funext n
  simp [sub]

theorem subst_id (v : V) : subst 1 v = v := by
  simp [subst, sub_id]

theorem subst_mul (d e : AddAut Z) (v : V) :
    subst (d*e) v = subst d (subst e v) := by
  simp [subst, sub_mul]

/-- Monomial substitutions form a representation. -/
def rho : AddAut Z →* AddAut V where
  toFun e :=
    { toFun := subst e
      invFun := subst e⁻¹
      left_inv v := by rw [← subst_mul, inv_mul_cancel, subst_id]
      right_inv v := by rw [← subst_mul, mul_inv_cancel, subst_id]
      map_add' _ _ := rfl }
  map_one' := AddEquiv.ext subst_id
  map_mul' a b := AddEquiv.ext (subst_mul a b)

theorem rho_apply (e : AddAut Z) (v : V) : rho e v = subst e v := rfl

theorem sub_add (e : AddAut Z) (f g : Coeff) : sub e (f+g) = sub e f + sub e g := rfl

theorem sub_sh (e : AddAut Z) (d : Z) (f : Coeff) :
    sub e (sh d f) = sh (e d) (sub e f) := by
  funext n
  simp only [sub, sh_apply, map_sub, AutComposition.inv_apply_self]

/-- The semidirect product relation in the Laurent model. -/
theorem conj_sh (r : Pair) (e : AddAut Z) (d : Z) :
    MulAut.conj (rho e) (E r (sh d)) = E r (sh (e d)) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  apply AddEquiv.ext
  intro v
  cases r <;> simp only [AutComposition.mul_apply, E_apply, rho_apply, row, subst, sub_add, sub_sh]

/-- Named root generators. -/
def x (r : Pair) (i : L) : AddAut V := E r (sh (idx i))
/-- Named shear generators. -/
def s (r : Pair) : AddAut V := rho (sigma r)

theorem root_x {a b c : Pair} (o : Oriented a b c) (i j : L) :
    cm (x a i) (x b j) = E c (sh (idx i + idx j)) := by
  rw [x, x, root o, sh_comp]

theorem shear {a b c : Pair} (o : Oriented a b c) :
    Shear (s a) (s b) (s c) := by
  have h : Shear (sigma a) (sigma b) (sigma c) :=
    ⟨row_comm o _ _, col_comm o _ _, root o _ _⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [s, cm, map_mul, map_one, map_inv] using congrArg rho h.ac
  · simpa only [s, cm, map_mul, map_one, map_inv] using congrArg rho h.bc
  · simpa only [s, cm, map_mul, map_one, map_inv] using congrArg rho h.ab

theorem shear_four : (s .r12 * (s .r21)⁻¹ * s .r12)^4 = 1 := by
  have h : (sigma .r12 * (sigma .r21)⁻¹ * sigma .r12)^4 = 1 := by
    apply AddEquiv.ext
    intro z
    simp only [show 4 = 2+2 from rfl, pow_add, pow_two, sigma, AutComposition.mul_apply,
      AutComposition.one_apply, E_apply, E_inv, row, AddMonoidHom.id_apply, AddMonoidHom.neg_apply]
    ext <;> abel_nf
  simpa only [s, map_mul, map_pow, map_inv, map_one] using congrArg rho h

#print axioms conj_sh

end MIPStar.ConnesModel
