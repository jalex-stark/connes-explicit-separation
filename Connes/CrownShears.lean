module

public import Connes.CrownPairs
public import Connes.RootSOS.Interface

@[expose] public section
/-! FINITE2 §2. Derive precisely the eighteen input laws of RootSOS, starting
from two centralities, the rotation order, and the relation [q,p]=u. -/
namespace MIPStar.Connes.Crown

open ConnesSeven ThomGame.Analysis

variable {d : ℕ} {x y z x' y' z' r : UnitaryMatrix d} {δ α β γ : ℝ}

/-- One oriented triangle of roots in the shear certificate. -/
structure Triangle (δ : ℝ) (x y z : UnitaryMatrix d) : Prop where
  ac : Near δ (ck x z) 1
  bc : Near δ (ck y z) 1
  ab : Near δ (ck x y) z

namespace Triangle

theorem mono (h : Triangle δ x y z) (t : δ ≤ α) : Triangle α x y z :=
  ⟨h.ac.mono t,h.bc.mono t,h.ab.mono t⟩

theorem turn (h : Triangle δ x y z) (a : Near α (ad r x) x')
    (b : Near β (ad r y) y') (c : Near γ (ad r z) z') :
    Triangle (δ+2*(α+β+γ)) x' y' z' := by
  have ax := a.pos
  have bx := b.pos
  have cx := c.pos
  exact ⟨((a.comm c).symm.trans (h.ac.conjugate_one r)).mono (by linarith),
    ((b.comm c).symm.trans (h.bc.conjugate_one r)).mono (by linarith),
    (((a.comm b).symm.trans (h.ab.conjugate_ck r)).trans c).mono (by linarith)⟩

theorem toLaws (h : Triangle δ x y z) :
    RootSOS.Laws (RootSOS.Close δ) x y z := by
  have w (u v : UnitaryMatrix d) : RootSOS.comm u v = ck u v := (formula u v).symm
  constructor <;> rw [w]
  · exact h.ac.sq
  · exact h.bc.sq
  · exact h.ab.sq

end Triangle

namespace Base.Inputs

variable {B : Base d} (h : B.Inputs δ)
include h

theorem turn_u : Near (2*δ) (ad B.r B.u) B.v := ad_twice h.cycle B.t

theorem back_v : Near (2*δ) (ad B.r⁻¹ B.v) B.u := ad_twice' h.cycle B.t

theorem shear_rows : RootSOS.UnsignedLaws B.shears (512*δ) := by
  have t := h.pos
  have a : Near 0 (ad B.r B.t) B.u := .refl _
  have b := h.turn_u
  have c : Near 0 (ad B.r B.v) B.t := by rw [v, ad_cancel]; exact .refl _
  have i : Near 0 (ad B.r⁻¹ B.t) B.v := .refl _
  have j : Near 0 (ad B.r⁻¹ B.u) B.t := by rw [u, ad_cancel']; exact .refl _
  have k := h.back_v
  have m := a.comm b
  have n := b.comm c
  have s := j.comm k
  have o := i.comm j
  rw [← ad_ck] at m n s o
  have l0 : Triangle δ B.t B.u B.p := ⟨h.tp,h.up,(Near.refl _).mono t⟩
  have l3 := l0.turn a b m
  have l4 := l0.turn i j o
  have l2 : Triangle (16*δ) B.q B.p B.u :=
    ⟨l3.ac.swap.mono (by linarith),h.up.swap.mono (by linarith),h.qp.mono (by linarith)⟩
  have l5 := l2.turn n m b
  have l1 := l2.turn s o j
  intro ix
  fin_cases ix
  · exact (l0.mono (show δ ≤ 512*δ by linarith)).toLaws
  · exact (l1.mono (α := 512*δ) (by linarith)).toLaws
  · exact (l2.mono (α := 512*δ) (by linarith)).toLaws
  · exact (l3.mono (α := 512*δ) (by linarith)).toLaws
  · exact (l4.mono (α := 512*δ) (by linarith)).toLaws
  · exact (l5.mono (α := 512*δ) (by linarith)).toLaws

#print axioms shear_rows

end Base.Inputs
end MIPStar.Connes.Crown
