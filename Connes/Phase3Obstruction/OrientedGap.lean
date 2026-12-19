import Connes.Phase3Obstruction.OrientedPair

/-! Adapt the five-coordinate sum of FlexGap. The three flat pairs
have clean commuting witnesses, including the last pair through
the near rotation of order three as in ResiduePairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
open Skew (diagonal)
open Weighted Finset
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

def Flat (δ : ℝ) (x y : UnitaryMatrix d) :=
  ∃ a b, Clean δ a b ∧ Near δ (ck a b) 1 ∧ Near (2*δ) x a ∧ Near (2*δ) y b

theorem targets {a b c r : UnitaryMatrix d} (cy : Near δ (r^3) 1)
    (cd : Near δ (ck c (ad r c)) 1) (oc : Near δ (c^19) 1)
    (i j : Fin 5) (hi : 2 ≤ i.val) (hj : i.val < j.val) :
    Flat δ (![a,b,c,ad r c,ad r⁻¹ c] i) (![a,b,c,ad r c,ad r⁻¹ c] j) := by
  have od := oc.conj r
  have oe := oc.conj r⁻¹
  rw [ad_pow,ad_one] at od oe
  have ce := cd.conjugate_one r⁻¹
  rw [ad_cancel'] at ce
  have e (t : UnitaryMatrix d) := (Near.refl t).mono (show 0 ≤ 2*δ by linarith only [cy.pos])
  have tr : (i=2 ∧ j=3) ∨ (i=2 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
  rcases tr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,⟨oc,od,Or.inr cd⟩,cd,e _,e _⟩
  · exact ⟨_,_,⟨oc,oe,Or.inr ce.swap⟩,ce.swap,e _,e _⟩
  · have p : Clean δ c (ad r c) := ⟨oc,od,Or.inr cd⟩
    exact ⟨_,_,p.conj r,cd.conjugate_one r,e _,(ad_twice cy c).symm⟩

theorem plane (s : Flat δ x y) {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    63/64*(metric d).dot X (loss x X) + 63/64*(metric d).dot X (loss y X) ≤
      (33/32)^2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        19500000*δ^2 := by
  obtain ⟨a,b,p,h,u,v⟩ := s
  exact planar p h u v hx

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

set_option maxHeartbeats 1100000 in
theorem fiveMean (b : Form E) (X : E) (R : Fin 5 → E) (δ : ℝ)
    (np : ∀ i, 0 ≤ b.dot X (R i))
    (pair : ∀ i j, 5/6*b.dot X (R i) + 2/3*b.dot X (R j) ≤
      (33/32)^2 * b.dot (R i + R j) (R i + R j) + 47000000*δ^2)
    (better : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val →
      63/64*b.dot X (R i) + 63/64*b.dot X (R j) ≤
      (33/32)^2 * b.dot (R i + R j) (R i + R j) + 19500000*δ^2)
    (single : ∀ i, b.dot (R i) (R i) ≤
      (4097/4096)^2 * b.dot X (R i) + 50000*δ^2) :
    1/20*b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) + 366000000*δ^2 := by
  have h : 3/4*b.dot X (R 0) + 3/4*b.dot X (R 1) ≤
      (33/32)^2 * b.dot (R 0 + R 1) (R 0 + R 1) + 47000000*δ^2 := by
    have v := pair 1 0
    rw [add_comm (R 1) (R 0)] at v
    linarith only [pair 0 1,v]
  have all := add_le_add
    (add_le_add (add_le_add h (pair 0 2)) (add_le_add (pair 0 3) (pair 0 4)))
    (add_le_add (add_le_add (pair 1 2) (pair 1 3)) (add_le_add (pair 1 4)
      (add_le_add (better 2 3 (by decide) (by decide))
      (add_le_add (better 2 4 (by decide) (by decide)) (better 3 4 (by decide) (by decide))))))
  have s := add_le_add (add_le_add (single 0) (single 1))
    (add_le_add (single 2) (add_le_add (single 3) (single 4)))
  have m : ∑ i, R i = R 0 + (R 1 + (R 2 + (R 3 + R 4))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  rw [m]
  simp only [b.add, b.add'] at all ⊢
  linarith only [all,s,np 0,np 1,np 2,np 3,np 4,sq_nonneg δ]

theorem gapMean [NeZero d] (H : Fin 5 → UnitaryMatrix d) (P : Fin 95 → UnitaryMatrix d)
    (mv : ∀ X, ∑ i, loss (H i) X = (10:ℝ) • (X - matrixLazyMarkov P X))
    (ord : ∀ i, Near δ ((H i)^19) 1)
    (c : ∀ i j, Residue.Close δ (2*δ) (H i) (H j))
    (b : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val → Flat δ (H i) (H j)) :
    FiniteMatrixWeakGap P (1/200) ((2^11*δ)^2) := by
  intro X hx
  have u := fiveMean (metric d) X (fun i => loss (H i) X) δ
    (fun i => Skew.nonneg _ X) (fun i j => angled (c i j) hx)
    (fun i j h w => plane (b i j h w) hx) (fun i => diagonal (ord i) hx)
  rw [metric_self, mv, (metric d).scale', hs_scale, cost_dot, cost_egy,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at u
  linarith only [u,sq_nonneg δ]

variable {d : ℕ} [NeZero d] {δ : ℝ}

theorem baseMeanWeak {B : Base d} (g : B.Inputs δ) :
    FiniteMatrixWeakGap B.powers (1/200) ((2^11*δ)^2) := by
  have ab : Clean δ B.a B.b := ⟨g.order,g.orders 1,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ab.conj B.y
  have za : Near δ (ad B.y B.c) B.a := Near.ad_inv.mpr (B.back g.za)
  have ca : Residue.Close δ δ B.c B.a :=
    ⟨_,_,bc.conj B.y,(Near.refl _).mono g.pos,za.symm⟩
  have h := representatives ab bc ca g.ra g.rb g.cycle g.cd
  exact gapMean B.H B.powers (Base.markov_powers B) g.orders h
    (targets (a := B.a) (b := B.b) g.cycle g.cd bc.oy)

theorem sixMeanWeak {B : Six d} (g : B.Strong δ) :
    FiniteMatrixWeakGap B.powers (1/200) ((2^11*δ)^2) := by
  have ab : Clean δ B.a B.b := ⟨g.oa,g.ob,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ⟨g.ob,g.oc,Or.inl ⟨g.bb,g.bc⟩⟩
  have ca : Clean δ B.c B.a := ⟨g.oc,g.oa,Or.inl ⟨g.cc,g.ca⟩⟩
  have h := representatives ab bc (ca.close g.oa.pos) g.ra g.rb g.cycle g.cd
  exact gapMean B.H B.powers (SixGap.markov_powers B) (SixGap.orders g) h
    (targets (a := B.a) (b := B.b) g.cycle g.cd bc.oy)

#print axioms baseMeanWeak
#print axioms sixMeanWeak
end
end MIPStar.Connes.Phase3Obstruction.Oriented
