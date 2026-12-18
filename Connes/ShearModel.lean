module

public import Connes.Shift

@[expose] public section
/-! Verifying GYZ's 48-generator presentation, arXiv:2610.10248v2 §3.
The ambient group here consists of additive automorphisms of V. -/
namespace MIPStar.ConnesModel

open ConnesRel
variable {a b c : Pair}

/-- Lattice displacement after a shear or its inverse. -/
def displacement (r : Pair) (rev : Bool) (i : L) : Z :=
  if i = src r then idx i + idx (if rev then opp (dest r) else dest r)
  else if i = opp (src r) then idx i + idx (if rev then dest r else opp (dest r))
  else idx i

theorem displacement_eq (r : Pair) (rev : Bool) (i : L) :
    signed (sigma r) rev (idx i) = displacement r rev i := by
  cases r <;> cases rev <;> cases i <;> decide

theorem rhs_eq (o : Oriented a b c) (r : Pair) (rev : Bool) (i : L) :
    rhs (x a) (x b) (x c) r rev i = E c (sh (displacement r rev i)) := by
  unfold rhs displacement
  split_ifs <;> first | exact root_x o _ _ | rfl

theorem act (o : Oriented a b c) (r : Pair) (rev : Bool) (i : L) :
    MulAut.conj (signed (s r) rev) (x c i) = rhs (x a) (x b) (x c) r rev i := by
  have hv : signed (s r) rev = rho (signed (sigma r) rev) := by
    cases rev <;> simp [s, signed]
  rw [rhs_eq o, hv, x, conj_sh, displacement_eq]

theorem recover (c r t : Pair) (i j : L)
    (e : twist (sigma r) (sigma t) (idx i) = idx j) :
    MulAut.conj (twist (s r) (s t)) (x c i) = x c j := by
  have hv : twist (s r) (s t) = rho (twist (sigma r) (sigma t)) := by
    simp only [twist, s, map_mul, map_pow, map_inv]
  rw [hv, x, conj_sh, e, x]

/-- All root relations, for any orientation of the indices. -/
theorem piece (o : Oriented a b c) : Piece (x a) (x b) (x c) s := by
  refine ⟨?_, fun _ _ => self_comm _ _ _, fun _ _ => row_comm o _ _,
    fun _ _ => col_comm o _ _, ?_, ?_, ?_, ?_, ?_, act o,
    recover _ _ _ _ _ (by decide), recover _ _ _ _ _ (by decide),
    recover _ _ _ _ _ (by decide)⟩
  · intro i
    rw [x, E_pow, sh_char, E_zero]
  · intro i
    rw [root_x o, show idx .z = 0 from rfl, add_zero, x]
  · intro i
    rw [root_x o, show idx .z = 0 from rfl, zero_add, x]
  · intro i j k
    rw [root_x o]
    exact comm_rev (row_comm o _ _)
  · intro i j k
    rw [root_x o]
    exact comm_rev (col_comm o _ _)
  · intro i j k
    rw [root_x o]
    exact self_comm _ _ _

/-- The concrete operators satisfy the entire presentation. -/
theorem model : Presentation x s :=
  ⟨piece .o123, piece .o132, piece .o213, piece .o231, piece .o312, piece .o321,
    shear .o123, shear .o132, shear .o213, shear .o231, shear .o312, shear .o321, shear_four⟩

#print axioms model

end MIPStar.ConnesModel
