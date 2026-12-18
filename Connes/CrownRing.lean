module

public import Connes.CrownSpec
public import Connes.Spin

@[expose] public section
/-! The unsigned geometric representation in CROWN.md. Coefficients are in
characteristic nineteen, and Laurent exponents are scaled by three. -/
namespace MIPStar.ConnesCrown

open ConnesSeven ConnesRel ConnesModel

/-- Coefficients on the integer exponent lattice. -/
abbrev Poly := Z → ZMod 19
/-- The three elementary components. -/
abbrev Col := Vec Poly
/-- The ambient group, before inserting the signs. -/
abbrev Aut := AddAut Col

def trn (d : Z) : Poly →+ Poly where
  toFun f n := f (n-d)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem trn_apply (d : Z) (f : Poly) (n : Z) : trn d f n = f (n-d) := rfl

theorem trn_comp (d e : Z) : (trn d).comp (trn e) = trn (d+e) := by
  apply AddMonoidHom.ext
  intro f
  funext p
  change f (p-d-e) = f (p-(d+e))
  rw [sub_sub]

def act (e : AddAut Z) (f : Poly) : Poly := fun n => f (e⁻¹ n)

def change (e : AddAut Z) (v : Col) : Col := (act e v.1, act e v.2.1, act e v.2.2)

theorem change_id (v : Col) : change 1 v = v := by ext <;> simp [change, act]

theorem change_mul (d e : AddAut Z) (v : Col) :
    change (d*e) v = change d (change e v) := by
  ext <;> simp [change, act]

/-- The exponent action on all components. -/
def subst19 : AddAut Z →* Aut where
  toFun e :=
    { toFun := change e
      invFun := change e⁻¹
      left_inv v := by rw [← change_mul, inv_mul_cancel, change_id]
      right_inv v := by rw [← change_mul, mul_inv_cancel, change_id]
      map_add' _ _ := rfl }
  map_one' := AddEquiv.ext change_id
  map_mul' a b := AddEquiv.ext (change_mul a b)

theorem subst19_apply (e : AddAut Z) (v : Col) : subst19 e v = change e v := rfl

theorem act_add (e : AddAut Z) (f g : Poly) : act e (f+g) = act e f + act e g := rfl

theorem act_trn (e : AddAut Z) (d : Z) (f : Poly) :
    act e (trn d f) = trn (e d) (act e f) := by
  funext n
  simp only [act, trn_apply, map_sub, AutComposition.inv_apply_self]

theorem conjugate (r : Pair) (e : AddAut Z) (d : Z) :
    ad (subst19 e) (E r (trn d)) = E r (trn (e d)) := by
  rw [ad, mul_inv_eq_iff_eq_mul]
  apply AddEquiv.ext
  intro v
  cases r <;> simp only [AutComposition.mul_apply, E_apply, subst19_apply, row, change, act_add, act_trn]

def x1 : Z := (3,0,0)
def x2 : Z := (0,3,0)
def x3 : Z := (0,0,3)
def a0 : Aut := E .r23 (trn 0)
def b0 : Aut := E .r31 (trn 0)
def c0 : Aut := E .r12 (trn x1)
def r0 : Aut := subst19 spin
def t0 : Aut := subst19 (sigma .r12)

theorem a_order : a0 ^ 19 = 1 := by
  have e : (19 : ℕ) • trn 0 = 0 := by
    apply AddMonoidHom.ext
    intro f
    funext n
    change ((19 : ℕ) • trn 0) f n = (0 : ZMod 19)
    simp only [AddMonoidHom.nsmul_apply, Pi.smul_apply, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  rw [a0, E_pow, e, E_zero]

theorem r_order : r0 ^ 3 = 1 := by
  have e : spin ^ 3 = 1 := by rw [pow_succ, pow_two]; rfl
  rw [r0, ← map_pow, e, map_one]

theorem rotate_c : ad r0 c0 = E .r12 (trn x2) := conjugate _ _ _

theorem rotate_back : ad r0⁻¹ c0 = E .r12 (trn x3) := by
  rw [r0, ← map_inv, c0, conjugate]
  rfl

theorem move_c : ad t0 (ad r0 c0) = ck (ck c0 a0) (ck b0 (ad r0 c0)) := by
  rw [rotate_c, t0, conjugate, c0, a0, b0, ck_cm, ck_cm, ck_cm,
    root .o123, root .o312, root .o132, trn_comp, trn_comp, trn_comp, add_zero, zero_add]
  rfl

private theorem forward :
    ad r0 t0 = subst19 (sigma .r23) := by
  rw [r0, t0, ← map_ad]
  rfl

private theorem backward :
    ad r0⁻¹ t0 = subst19 (sigma .r31) := by
  rw [r0, t0, ← map_inv, ← map_ad]
  rfl

private theorem law {i j k : Pair} (o : Oriented i j k) :
    ck (subst19 (sigma i)) (subst19 (sigma j)) = subst19 (sigma k) := by
  rw [← map_ck, ck_cm, sigma, sigma, root o]
  rfl

private theorem fixed {a b : Aut} (h : ad a b = b) : a*b = b*a :=
  mul_inv_eq_iff_eq_mul.mp h

/-- All geometric hypotheses, including the only nonlinear coefficient substitution. -/
theorem geometry : Geometry a0 b0 c0 r0 t0 := by
  refine ⟨?_, a_order, r_order, fixed (conjugate .r23 spin 0)⟩
  constructor
  · exact fixed (conjugate .r31 spin 0)
  · rw [rotate_c, c0]
    exact (comm_iff _ _).mp (self_comm ..)
  · rw [a0, b0, ck_cm, root .o231]
    exact ((comm_iff _ _).mp (row_comm .o231 _ _)).symm
  · rw [a0, b0, ck_cm, root .o231]
    exact ((comm_iff _ _).mp (col_comm .o231 _ _)).symm
  · rw [forward, t0, law .o123, ← map_mul, ← map_mul]
    exact congrArg subst19 ((comm_iff _ _).mp (row_comm .o123 _ _))
  · rw [forward, t0, law .o123, ← map_mul, ← map_mul]
    exact congrArg subst19 ((comm_iff _ _).mp (col_comm .o123 _ _))
  · rw [forward, backward, t0, law .o231, law .o123, law .o213]
  · exact fixed (conjugate .r23 (sigma .r12) 0)
  · exact fixed (conjugate .r31 (sigma .r12) 0)
  · exact fixed (conjugate .r12 (sigma .r12) x1)
  · rw [rotate_back]
    exact fixed (conjugate .r12 (sigma .r12) x3)
  · exact move_c

#print axioms geometry

end MIPStar.ConnesCrown
