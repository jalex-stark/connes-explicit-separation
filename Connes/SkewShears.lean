module

public import Connes.HeatTightChannels
public import Connes.ResidueGap

@[expose] public section
/-! SKEW §1. A centrality already occurs in one of the first
three triangles. Rotate only the missing bracket comparison. -/
namespace MIPStar.Connes.Skew

open ConnesSeven ThomGame.Analysis Crown Crown.Base Weighted Accel

variable {d : ℕ} {B : Base d} {δ q : ℝ}

theorem rows (h : B.Inputs δ) : RootSOS.UnsignedLaws B.shears (19*δ) := by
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
  have l2 : Triangle (19*δ) B.q B.p B.u :=
    ⟨l3.ac.swap.mono (by linarith),h.up.swap.mono (by linarith),h.qp.mono (by linarith)⟩
  have l5 : Triangle (19*δ) (ck B.v B.t) B.q B.v :=
    ⟨l4.ac.swap.mono (by linarith),l3.bc.swap.mono (by linarith),
      (((n.comm m).symm.trans (h.qp.conjugate_ck B.r)).trans b).mono (by linarith)⟩
  have l1 : Triangle (19*δ) B.p (ck B.v B.t) B.t :=
    ⟨l0.ac.swap.mono (by linarith),l4.bc.swap.mono (by linarith),
      (((s.comm o).symm.trans (h.qp.conjugate_ck B.r⁻¹)).trans j).mono (by linarith)⟩
  intro ix
  fin_cases ix
  · exact (l0.mono (show δ ≤ 19*δ by linarith)).toLaws
  · exact l1.toLaws
  · exact l2.toLaws
  · exact (l3.mono (α := 19*δ) (by linarith)).toLaws
  · exact (l4.mono (α := 19*δ) (by linarith)).toLaws
  · exact l5.toLaws

theorem first (g : B.Inputs δ) (hd : 2^13*δ ≤ q) : Global B.shears q := by
  have h := g.pos
  apply Global.of_weak (ShearSharp.shear_weak_gap_of_params _ (by positivity) (rows g)
    (1/200) (31/400) 400 (by norm_num) (by norm_num)) le_rfl
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hd,h]) _

theorem other {S : Six d} (g : S.Strong δ) (hd : 2^13*δ ≤ q) : Global S.shears q := by
  let A : Base d := ⟨1,S.r,S.t,1⟩
  have a : A.Inputs δ := by
    refine ⟨?_,g.cycle,?_,?_,?_,?_,?_,?_,?_,g.tp,g.up,g.qp,?_,?_,?_,?_,?_⟩ <;>
      simp only [Base.b,Base.c,Base.z,Base.d1,Base.e,A,ad,ck,
        one_pow,inv_one,one_mul,mul_one,mul_inv_cancel] <;>
      exact (Near.refl _).mono g.cycle.pos
  rw [show S.shears = A.shears by rfl]
  exact first a hd

#print axioms rows
#print axioms first
#print axioms other
end MIPStar.Connes.Skew
