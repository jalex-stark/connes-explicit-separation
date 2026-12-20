import Connes.GapFormal.QuadProjectLaw

/-! costpower.tex eq:quadratic. Product perturbation fixes the inspected graph. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


open ScalePrice ScalePrice.Wire
variable {M F : Type} [Fintype M] [Field F]

variable {C X : Type} [AddCommGroup C] [Fintype C] [Fintype X] [Nonempty X]
  (d : Projection F C X)


/-- Coefficients, with optional compression of the constant term (eq:quadratic). -/
abbrev Address (M F C : Type) := C × Tail (Option M) F

/-- Evaluate the address before applying the final output projection (eq:quadratic). -/
def raw (i : Address M F C) (t : Site M F) :=
  i.1 + d.π (tail i.2 (coords t))

/-- Addressed word at all positions (eq:quadratic). -/
def word (i : Address M F C) (t : Site M F) := d.name (raw d i t)

variable [DecidableEq M]

/-- Change the address by a multiple of the inspected graph equation (eq:quadratic). -/
def shift (h : Aff M F) (l : Aff (Option M) F) : Address M F C :=
  (d.π ((plane h).1*l.1),perturb (plane h) l)

/-- Compute the raw change under a product perturbation (eq:quadratic). -/
theorem move (h : Aff M F) (i : Address M F C) (l : Aff (Option M) F) (t : Site M F) :
    raw d (i+shift d h l) t =
      raw d i t + d.π ((t.2-ev h t.1)*ev l (coords t)) := by
  rw [← plane_eq,← product]
  simp only [raw,Prod.fst_add,Prod.snd_add,shift,tail_add,map_add]
  abel

/-- The perturbation fixes every inspected letter (eq:quadratic). -/
lemma fixed (h : Aff M F) (i : Address M F C) (l : Aff (Option M) F) (t : M → F) :
    word d (i+shift d h l) (t,ev h t) = word d i (t,ev h t) := by
  simp only [word,move,sub_self,zero_mul,map_zero,add_zero]

/-- At an outside site the change is a nonzero multiple of a fresh affine value (eq:quadratic). -/
lemma vary (h : Aff M F) (i : Address M F C) (l : Aff (Option M) F) (t : Other M F) :
    word d (i+shift d h l) (outside h t) =
      d.name (raw d i (outside h t) + d.π (t.2.val * ev l (coords (outside h t)))) := by
  simp only [word,move,outside,add_sub_cancel_left]

#print axioms move
#print axioms fixed
#print axioms vary
end MIPStar.GapFormal.Power
