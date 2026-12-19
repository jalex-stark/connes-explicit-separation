import Connes.Phase3Obstruction.CenterPairs

/-! The two inner commutators use four distinct lamps. After rotation
the same permutation applies to both pairs. Sum their energies first. -/
namespace MIPStar.Connes.Phase3Obstruction.Variance
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset Residue
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {X : CMatrix d} {δ : ℝ}

def Bridges (B : Six d) (δ : ℝ) :=
  ∀ i j, Residue.Close δ (2*δ) (B.H i) (B.H j)

theorem baseBridges {A : Base d} (g : A.Inputs δ) : Bridges (initial A) δ := by
  have ab : Clean δ A.a A.b := ⟨g.order,g.orders 1,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ A.b A.c := ab.conj A.y
  have za : Near δ (ad A.y A.c) A.a := Near.ad_inv.mpr (A.back g.za)
  have ca : Residue.Close δ δ A.c A.a :=
    ⟨_,_,bc.conj A.y,(Near.refl _).mono g.pos,za.symm⟩
  exact representatives ab bc ca g.ra g.rb g.cycle g.cd

theorem sixBridges (g : B.Strong δ) : Bridges B δ := by
  have ab : Clean δ B.a B.b := ⟨g.oa,g.ob,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ⟨g.ob,g.oc,Or.inl ⟨g.bb,g.bc⟩⟩
  have ca : Clean δ B.c B.a := ⟨g.oc,g.oa,Or.inl ⟨g.cc,g.ca⟩⟩
  exact representatives ab bc (ca.close g.oa.pos) g.ra g.rb g.cycle g.cd

variable [NeZero d]

theorem permuted (B : Six d) (X : CMatrix d) (e : Equiv.Perm (Fin 5)) :
    let a := fun i => (metric d).dot X (loss (B.H (e i)) X)
    a 2+a 0+(a 1+a 3) ≤ 10*cost B.powers X := by
  have t : ∑ i, (metric d).dot X (loss (B.H i) X) = 10*cost B.powers X := by
    have u := congrArg ((metric d).dot X) (SixGap.markov_powers B X)
    rw [(metric d).scale',cost_dot] at u
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Form.add'] at u ⊢
    exact u
  have h := (Equiv.sum_comp e (fun i => (metric d).dot X (loss (B.H i) X))).trans t
  have five (f : Fin 5 → ℝ) : ∑ i, f i = f 0+(f 1+(f 2+(f 3+f 4))) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    rfl
  rw [five] at h
  linarith only [h,Skew.nonneg (B.H (e 4)) X]

def Motion (B : Six d) (X : CMatrix d) (w : ℝ) :=
  disp (ck B.c B.a) X ^ 2 + disp (ck B.b B.d1) X ^ 2 ≤ w

theorem rotate (p : Bridges B δ) (hx : matrixOpNorm X ≤ 1)
    (r : UnitaryMatrix d) (e : Equiv.Perm (Fin 5))
    (h : ∀ i, Near (2*δ) (ad r (B.H i)) (B.H (e i))) :
    Motion B (act r⁻¹ X) (60*cost B.powers X + 130000000*δ^2) := by
  have a := angle (p (e 2) (e 0)) hx (h 2) (h 0)
  have b := angle (p (e 1) (e 3)) hx (h 1) (h 3)
  rw [←ad_ck,←disp_ad] at a b
  unfold Motion
  change disp (ck (B.H 2) (B.H 0)) (act r⁻¹ X) ^ 2 +
    disp (ck (B.H 1) (B.H 3)) (act r⁻¹ X) ^ 2 ≤ _
  linarith only [a,b,permuted B X e]

theorem direct (p : Bridges B δ) (hx : matrixOpNorm X ≤ 1) (hp : 0 ≤ δ) :
    Motion B X (60*cost B.powers X + 130000000*δ^2) := by
  have n (i) : Near (2*δ) (B.H i) (B.H i) := (Near.refl _).mono (by positivity)
  have a := angle (p 2 0) hx (n 2) (n 0)
  have b := angle (p 1 3) hx (n 1) (n 3)
  unfold Motion
  change disp (ck (B.H 2) (B.H 0)) X ^ 2 + disp (ck (B.H 1) (B.H 3)) X ^ 2 ≤ _
  have t := permuted B X (Equiv.refl _)
  simp only [Equiv.refl_apply] at t
  linarith only [a,b,t]

#print axioms rotate
#print axioms direct
end MIPStar.Connes.Phase3Obstruction.Variance
