import Connes.GapFormal.QuadShift

/-! costpower.tex eq:quadratic. Close the independent refresh hypothesis by translation. -/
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
variable [Fintype F] [DecidableEq F] [DecidableEq M]


/-- Randomly translate the coefficients by a product of two affine forms (eq:quadratic). -/
def refill (h : Aff M F) :
    Refill ((inspect M F).see h) ((inspect M F).rest h) (word d) (Aff (Option M) F) where
  p := Draw.uniform _
  go i l := i + shift d h l
  fixed := fixed d h
  steady f := by
    rw [Draw.flip]
    refine (Draw.cong _ (g := fun _ => (Draw.uniform (Address M F C)).E f) ?_).trans
      (Draw.const ..)
    exact fun l => uniform_equiv (Equiv.addRight (shift d h l)) f
  fresh i := by
    change Letters _ (fun t l => word d (i+shift d h l) (outside h t))
    simp only [vary]
    exact (graph_law.reindex (fun t => coords (outside h t))
      (coords_inj.comp (outside_inj h))).project
        (fun t a => d.name (raw d i (outside h t) + d.π (t.2.val*a)))
        (fun t f => d.affine _ t.2.ne_zero f)

omit [Field F] [AddCommGroup C] [DecidableEq F] in
/-- Count the compressed quadratic addresses including the projected constant (eq:quadratic). -/
theorem address_card :
    Fintype.card (Address M F C) = Fintype.card C *
      (Fintype.card F ^ (Fintype.card M+1) *
        Fintype.card F ^ Nat.choose (Fintype.card M+2) 2) := by
  simp only [Address,Tail,Fintype.card_prod,Fintype.card_fun,Sym2.card,Fintype.card_option]

#print axioms refill
#print axioms address_card
end MIPStar.GapFormal.Power
