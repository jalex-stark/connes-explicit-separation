import Connes.Phase3Obstruction.RayGap
import Connes.SkewShears

/-! Keep the unequal pointwise tolerances in the six triangles of
SkewShears. Derive the two centralities in row 3 separately by the
conjugation calculation in CrownShears. -/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open ConnesSeven AltPort Crown Crown.Base Weighted Accel
variable {d : ℕ} {B : Base d} {δ q : ℝ}
set_option maxHeartbeats 850000

theorem bounds {x y z : UnitaryMatrix d} {a b c : ℝ}
    (h : Near a (ck x z) 1) (k : Near b (ck y z) 1) (l : Near c (ck x y) z) :
    Bounds (RootSOS.uCost d) x y z a b c := by
  have w (u v : UnitaryMatrix d) : RootSOS.comm u v = ck u v := (formula u v).symm
  have p {u v : UnitaryMatrix d} {e : ℝ} (m : Near e u v) :
      (RootSOS.uCost d).dist u v ≤ e := by
    change (RootSOS.uCost d).Near e u v
    rw [RootSOS.near_iff m.pos]
    exact m.sq
  constructor <;> rw [w]
  · exact p h
  · exact p k
  · exact p l

theorem oriented (h : B.Inputs (36*δ)) (hc : Near δ (B.r^3) 1) : Entries B.shears (RootSOS.uCost d) δ := by
  have t := h.pos
  have a : Near 0 (ad B.r B.t) B.u := .refl _
  have b : Near (2*δ) (ad B.r B.u) B.v := ad_twice hc B.t
  have c : Near 0 (ad B.r B.v) B.t := by rw [v, ad_cancel]; exact .refl _
  have i : Near 0 (ad B.r⁻¹ B.t) B.v := .refl _
  have j : Near 0 (ad B.r⁻¹ B.u) B.t := by rw [u, ad_cancel']; exact .refl _
  have k : Near (2*δ) (ad B.r⁻¹ B.v) B.u := ad_twice' hc B.t
  have m := a.comm b
  have n := b.comm c
  have s := j.comm k
  have o := i.comm j
  rw [← ad_ck] at m n s o
  have l0 : Triangle (36*δ) B.t B.u B.p := ⟨h.tp,h.up,(Near.refl _).mono t⟩
  have ac : Near (44*δ) (ck B.u B.q) 1 :=
    ((a.comm m).symm.trans (h.tp.conjugate_one B.r)).mono (by linarith)
  have bc : Near (48*δ) (ck B.v B.q) 1 :=
    ((b.comm m).symm.trans (h.up.conjugate_one B.r)).mono (by linarith)
  have l4 := l0.turn i j o
  have l1 : Near (44*δ) (ck B.p (ck B.v B.t)) B.t :=
    (((s.comm o).symm.trans (h.qp.conjugate_ck B.r⁻¹)).trans j).mono (by linarith)
  have l5 : Near (54*δ) (ck (ck B.v B.t) B.q) B.v :=
    (((n.comm m).symm.trans (h.qp.conjugate_ck B.r)).trans b).mono (by linarith)
  have aj := l4.ac.mono (show 36*δ+2*(0+0+2*(0+0)) ≤ 36*δ by linarith)
  have bj := l4.bc.mono (show 36*δ+2*(0+0+2*(0+0)) ≤ 36*δ by linarith)
  intro ix
  fin_cases ix <;> norm_num [kind]
  · exact bounds h.tp h.up (.refl _)
  · exact bounds h.tp.swap bj.swap l1
  · exact bounds ac.swap h.up.swap h.qp
  · exact bounds ac bc (.refl _)
  · exact bounds aj bj (.refl _)
  · exact bounds aj.swap bc.swap l5

theorem first (g : B.Inputs (36*δ)) (hc : Near δ (B.r^3) 1) :
    FiniteMatrixWeakGap B.shears (1/100) ((32768*δ)^2) :=
  gap _ hc.pos (oriented g hc) _ (17/500) _ (by norm_num) (by norm_num)

theorem other {S : Six d} (g : S.Strong (36*δ)) (hc : Near δ (S.r^3) 1) :
    FiniteMatrixWeakGap S.shears (1/100) ((32768*δ)^2) := by
  let A : Base d := ⟨1,S.r,S.t,1⟩
  have a : A.Inputs (36*δ) := by
    refine ⟨?_,g.cycle,?_,?_,?_,?_,?_,?_,?_,g.tp,g.up,g.qp,?_,?_,?_,?_,?_⟩ <;>
      simp only [Base.b,Base.c,Base.z,Base.d1,Base.e,A,ad,ck,
        one_pow,inv_one,one_mul,mul_one,mul_inv_cancel] <;>
      exact (Near.refl _).mono g.cycle.pos
  rw [show S.shears = A.shears by rfl]
  exact first a hc

#print axioms oriented
#print axioms first
#print axioms other
end MIPStar.Connes.Phase3Obstruction.Ray
