import Deprecated.Connes.Phase3Obstruction.FlexLines

/-!
Use the mean costs in the five-generator sum from SkewFlat,
SkewSum, SkewGap and SkewLamps. The original order estimate stays intact.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
open Skew (off_bound diagonal flat_end)
open Weighted Finset
variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}

theorem angledMean (g : Residue.Close δ (2*δ) x y) (hx : matrixOpNorm X ≤ 1) :
    5/6*(metric d).dot X (loss x X) + 2/3*(metric d).dot X (loss y X) ≤
      (33/32)^2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        162000000*δ^2 := by
  obtain ⟨a,b,p,u,v⟩ := g
  exact (pairMean (chartMean p u v hx) p.ox.pos).1.trans (by linarith only [sq_nonneg δ])

theorem planarMean (g : Residue.Close δ (2*δ) x y) (hx : matrixOpNorm X ≤ 1)
    (h : Near (5*δ) (ck x y) 1) :
    63/64*(metric d).dot X (loss x X) + 63/64*(metric d).dot X (loss y X) ≤
      (33/32)^2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        162000000*δ^2 := by
  obtain ⟨a,b,p,u,v⟩ := g
  have s : Near (13*δ) (ck a b) 1 := ((u.comm v).symm.trans h).mono (by linarith)
  exact (pairMean (chartMean p u v hx) p.ox.pos).2.trans (by
    linarith only [off_bound s hx,sq_nonneg δ])

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

set_option maxHeartbeats 1100000 in
theorem fiveMean (b : Form E) (X : E) (R : Fin 5 → E) (δ : ℝ)
    (np : ∀ i, 0 ≤ b.dot X (R i))
    (pair : ∀ i j, 5/6*b.dot X (R i) + 2/3*b.dot X (R j) ≤
      (33/32)^2 * b.dot (R i + R j) (R i + R j) + 162000000*δ^2)
    (better : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val →
      63/64*b.dot X (R i) + 63/64*b.dot X (R j) ≤
      (33/32)^2 * b.dot (R i + R j) (R i + R j) + 162000000*δ^2)
    (single : ∀ i, b.dot (R i) (R i) ≤
      (4097/4096)^2 * b.dot X (R i) + 50000*δ^2) :
    1/20*b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) + 1550000000*δ^2 := by
  have h : 3/4*b.dot X (R 0) + 3/4*b.dot X (R 1) ≤
      (33/32)^2 * b.dot (R 0 + R 1) (R 0 + R 1) + 162000000*δ^2 := by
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
    (b : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val → Near (5*δ) (ck (H i) (H j)) 1) :
    FiniteMatrixWeakGap P (1/200) ((2^12*δ)^2) := by
  intro X hx
  have u := fiveMean (metric d) X (fun i => loss (H i) X) δ
    (fun i => Skew.nonneg _ X) (fun i j => angledMean (c i j) hx)
    (fun i j h w => planarMean (c i j) hx (b i j h w)) (fun i => diagonal (ord i) hx)
  rw [metric_self, mv, (metric d).scale', hs_scale, cost_dot, cost_egy,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at u
  linarith only [u,sq_nonneg δ]

variable {d : ℕ} [NeZero d] {δ : ℝ}

theorem baseMeanWeak {B : Base d} (g : B.Inputs δ) :
    FiniteMatrixWeakGap B.powers (1/200) ((2^12*δ)^2) := by
  have ab : Clean δ B.a B.b := ⟨g.order,g.orders 1,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ab.conj B.y
  have za : Near δ (ad B.y B.c) B.a := Near.ad_inv.mpr (B.back g.za)
  have ca : Residue.Close δ δ B.c B.a :=
    ⟨_,_,bc.conj B.y,(Near.refl _).mono g.pos,za.symm⟩
  have h := representatives ab bc ca g.ra g.rb g.cycle g.cd
  exact gapMean B.H B.powers (Base.markov_powers B) g.orders h
    (flat_end (a := B.a) (b := B.b) g.cycle g.cd)

theorem sixMeanWeak {B : Six d} (g : B.Strong δ) :
    FiniteMatrixWeakGap B.powers (1/200) ((2^12*δ)^2) := by
  have ab : Clean δ B.a B.b := ⟨g.oa,g.ob,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ⟨g.ob,g.oc,Or.inl ⟨g.bb,g.bc⟩⟩
  have ca : Clean δ B.c B.a := ⟨g.oc,g.oa,Or.inl ⟨g.cc,g.ca⟩⟩
  have h := representatives ab bc (ca.close g.oa.pos) g.ra g.rb g.cycle g.cd
  exact gapMean B.H B.powers (SixGap.markov_powers B) (SixGap.orders g) h
    (flat_end (a := B.a) (b := B.b) g.cycle g.cd)

#print axioms baseMeanWeak
#print axioms sixMeanWeak
end
end MIPStar.Connes.Phase3Obstruction
