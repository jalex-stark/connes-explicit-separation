import Connes.Dinur.BridgePath.Plane

/-! A common coordinate space for all four labels of a binary injection.
Write q=Jᵀv. Replacing q by a target value changes only the two split
coordinates of v, and preserves its component in the kernel of Jᵀ. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath

variable {U : Type} [AddCommGroup U] {H : Twist U} {x y : U}

namespace Plane
variable (C : Plane H x y)

def move (v : U) (a : Four) := v + combine C.p C.q (Four.plus (H.proj x y v) a)

theorem proj_move (v : U) (a : Four) : H.proj x y (C.move v a) = a := by
  rw [move, H.proj_add, C.section_proj, Four.plus_cancel]

theorem restore (v : U) (a : Four) : C.move (C.move v a) (H.proj x y v) = v := by
  rw [move, C.proj_move, Four.plus_comm a, move, add_assoc, C.two, add_zero]

theorem move_add (v w : U) (a b : Four) :
    C.move (v+w) (Four.plus a b) = C.move v a + C.move w b := by
  unfold move
  rw [H.proj_add, Four.plus_mix, combine_plus C.two, add_add_add_comm]

def left (C : Plane H x y) : U →+ U :=
  AddMonoidHom.mk' (fun v => combine x y (H.proj x y v)) fun v w => by
    simp only [H.proj_add, combine_plus C.two]

def right (t : Four) : U →+ U :=
  AddMonoidHom.mk' (fun v => C.move v (Four.twist t (H.proj x y v))) fun v w => by
    simp only [H.proj_add, Four.linear, C.move_add]

theorem left_apply (v : U) : C.left v = combine x y (H.proj x y v) := rfl

theorem right_apply (t : Four) (v : U) :
    C.right t v = C.move v (Four.twist t (H.proj x y v)) := rfl

theorem proj_right (t : Four) (v : U) :
    H.proj x y (C.right t v) = Four.twist t (H.proj x y v) := C.proj_move v _

theorem symmetric (t : Four) (v w : U) :
    H.bit (C.left v) (C.right t w) = H.bit (C.left w) (C.right t v) := by
  rw [C.left_apply, C.left_apply, H.bit_combine, H.bit_combine, C.proj_right,
    C.proj_right, Four.symmetric]

/-- Retain exactly the points with nonzero first component. -/
abbrev Kept (H : Twist U) (x y : U) := {v : U // H.proj x y v ≠ Four.O}

/-- This bijection gives both the precise retained fraction and the sampling
identity. Its inverse recovers the label from the nonzero coefficient and w. -/
def reparam : Four × Kept H x y ≃ Four.NZ × U where
  toFun z := (⟨H.proj x y z.2.val, z.2.property⟩, C.right z.1 z.2.val)
  invFun z := (Four.solve z.1.val (H.proj x y z.2),
    ⟨C.move z.2 z.1.val, by rw [C.proj_move]; exact z.1.property⟩)
  left_inv := by
    rintro ⟨t,⟨v,hv⟩⟩
    apply Prod.ext
    · change Four.solve (H.proj x y v) (H.proj x y (C.right t v)) = t
      rw [C.proj_right, Four.solve_twist _ _ hv]
    · exact Subtype.ext (C.restore v (Four.twist t (H.proj x y v)))
  right_inv := by
    rintro ⟨⟨q,hq⟩,w⟩
    apply Prod.ext
    · exact Subtype.ext (C.proj_move w q)
    · change C.right (Four.solve q (H.proj x y w)) (C.move w q) = w
      rw [C.right_apply, C.proj_move, Four.twist_solve _ _ hq, C.restore]

include C in
theorem kept_card [Fintype U] : 3 * Fintype.card U = 4 * Fintype.card (Kept H x y) := by
  simpa only [Fintype.card_prod, Four.card, Four.card_nz] using
    (Fintype.card_congr C.reparam).symm

end Plane
#print axioms Plane.symmetric
#print axioms Plane.reparam
end MIPStar.Connes.Dinur.BridgePath
