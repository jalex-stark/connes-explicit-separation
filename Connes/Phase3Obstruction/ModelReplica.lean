import Connes.Phase3Obstruction.ModelArcs

/-! Every fixed or mixed pair uses one simultaneous conjugate of
(a,b) or (b,a). Change the first entry at the end of the construction,
as in the representative approach of ResiduePairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Model
open AltPort Crown ConnesSeven FiveSharp Weighted
set_option maxHeartbeats 830000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {B : Base d} {ε : ℝ}

def Replica (D : CMatrix d) (ε : ℝ) (x y : UnitaryMatrix d) :=
  ∃ r a b, Section D ε a b ∧ disp r D ≤ 3*ε ∧
    WeightedNear D (53*ε) x (ad r a) ∧ y = ad r b

variable (h : Accel.Raw B D ε)
include h

theorem ab : Section D ε B.a B.b := by
  have p := h.pos
  exact ⟨h.a.trans (by linarith),h.b,(disp_ck _ _ _).trans (by linarith only [h.a,h.b]),
    h.orders 0,h.orders 1,h.na.near.mono (by linarith),h.nb.near.mono (by linarith)⟩

theorem ba : Section D ε B.b B.a := by
  have m : Accel.Pair D (168*ε) B.a B.b := ⟨h.na.near,h.nb.near⟩
  have n := m.swap.mono (show _ ≤ 184*ε by linarith only [disp_ck B.a B.b D,h.a,h.b])
  exact ⟨h.b,h.a.trans (by linarith only [h.pos]),(disp_ck _ _ _).trans (by linarith only [h.a,h.b]),
    h.orders 1,h.orders 0,n.first,n.second⟩

theorem reps :
    let t := fun i j => Replica D ε (B.H i) (B.H j)
    t 0 1 ∧ t 0 2 ∧ t 0 3 ∧ t 0 4 ∧ t 1 2 ∧ t 1 3 ∧ t 1 4 := by
  have p := h.pos
  have yr : disp B.r⁻¹ D ≤ ε := by rw [disp_inv];exact h.r
  have dd : disp (B.y*B.y) D ≤ 2*ε := (disp_mul _ _ _).trans (by linarith only [h.y])
  have mul (x y z : UnitaryMatrix d) : ad (x*y) z = ad x (ad y z) := by
    simp only [ad,mul_inv_rev,mul_assoc]
  have ac : WeightedNear D (39*ε) B.a (ad (B.y*B.y) B.b) := by
    rw [mul]
    exact h.wrap_a.near.symm
  have e (x : UnitaryMatrix d) : WeightedNear D (53*ε) x x := (WeightedNear.refl _ _).mono
    (by positivity)
  have a (r : UnitaryMatrix d) (u : disp r D ≤ ε) {w : ℝ}
      (v : WeightedNear D w (ad r B.a) B.a) (l : w ≤ 11*ε) :
      Replica D ε B.a (ad r B.c) := by
    refine ⟨r*(B.y*B.y),_,_,ba h,(disp_mul _ _ _).trans (by linarith only [u,dd]),?_,?_⟩
    · rw [mul]
      have n := v.symm.trans ((ac.left r).right r⁻¹)
      rw [disp_inv] at n
      exact n.mono (by linarith only [u,l,p])
    · rw [mul,mul]
      rfl
  have b (r : UnitaryMatrix d) (u : disp r D ≤ ε) {w : ℝ}
      (v : WeightedNear D w (ad r B.b) B.b) (l : w ≤ 51*ε) :
      Replica D ε B.b (ad r B.c) := by
    refine ⟨r*B.y,_,_,ab h,(disp_mul _ _ _).trans (by linarith only [u,h.y,p]),?_,?_⟩
    · rw [mul]
      exact v.symm.mono (by linarith only [l,p])
    · rw [mul]
      rfl
  refine ⟨?_,?_,a _ h.r h.ra_fix.near (by linarith),a _ yr h.ra_back.near le_rfl,
    ?_,b _ h.r h.rb_fix.near (by linarith),b _ yr h.rb_back.near le_rfl⟩
  · refine ⟨1,_,_,ab h,(disp_one D).le.trans (by positivity),?_,?_⟩
    · simpa only [ad,one_mul,inv_one,mul_one] using e B.a
    · simp only [ad,one_mul,inv_one,mul_one];rfl
  · refine ⟨B.y*B.y,_,_,ba h,dd.trans (by linarith),ac.mono (by linarith),?_⟩
    rw [mul]
    rfl
  · exact ⟨B.y,_,_,ab h,h.y.trans (by linarith),e _,rfl⟩

#print axioms reps
end MIPStar.Connes.Phase3Obstruction.Model
