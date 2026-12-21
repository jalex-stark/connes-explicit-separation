import Deprecated.Connes.Phase3Obstruction.BendAngles

/-! Adapt the five-coordinate sum of FlexGap. The three flat pairs
have clean commuting witnesses, including the last pair through
the near rotation of order three as in ResiduePairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Bend
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
open Steep (Bound)
open Weighted Finset
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

open Oriented (Flat targets)

theorem plane (s : Flat δ x y) {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    97049/100000*(metric d).dot (loss x X) (loss x X) + 97049/100000*(metric d).dot (loss y X) (loss y X) ≤
      (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        20900000*δ^2 := by
  obtain ⟨a,b,p,h,u,v⟩ := s
  exact planar p h u v hx

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

set_option maxHeartbeats 1100000 in
theorem fiveMean (b : Form E) (X : E) (R : Fin 5 → E) (δ : ℝ)
    (np : ∀ i, 0 ≤ b.dot X (R i))
    (fixed : 7525/10000*b.dot (R 0) (R 0) + 7525/10000*b.dot (R 1) (R 1) ≤
      b.dot (R 0 + R 1) (R 0 + R 1) + 50100000*δ^2)
    (pair : ∀ i j, 8306/10000*b.dot (R i) (R i) + 64943/100000*b.dot (R j) (R j) ≤
      b.dot (R i + R j) (R i + R j) + 50100000*δ^2)
    (better : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val →
      97049/100000*b.dot (R i) (R i) + 97049/100000*b.dot (R j) (R j) ≤
      b.dot (R i + R j) (R i + R j) + 20900000*δ^2)
    (single : ∀ i, b.dot (R i) (R i) ≥
      159/160 * b.dot X (R i) - 80*δ^2) :
    10/42*b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) + 414000000*δ^2 := by
  have all := add_le_add
    (add_le_add (add_le_add fixed (pair 0 2)) (add_le_add (pair 0 3) (pair 0 4)))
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
  linarith only [all,s,b.pos (R 0),b.pos (R 1),np 0,np 1,np 2,np 3,np 4,sq_nonneg δ]

theorem gapMean [NeZero d] (H : Fin 5 → UnitaryMatrix d) (P : Fin 95 → UnitaryMatrix d)
    (mv : ∀ X, ∑ i, loss (H i) X = (10:ℝ) • (X - matrixLazyMarkov P X))
    (ord : ∀ i, Near δ ((H i)^19) 1)
    (c : ∀ i j, Residue.Close δ (2*δ) (H i) (H j))
    (b : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val → Flat δ (H i) (H j)) :
    Bound P (2^11*δ) := by
  intro X hx
  have one (i : Fin 5) : (metric d).dot (loss (H i) X) (loss (H i) X) ≥
      159/160 * (metric d).dot X (loss (H i) X) - 80*δ^2 := by
    have p : disp (H i ^ 19) X ≤ 2*δ := by
      have k := (ord i).disp hx
      have v := disp_pow (H i) 0 X
      rw [pow_zero,Nat.cast_zero,zero_mul] at v
      linarith only [k,v]
    linarith only [Tangent.oneAxis (H i) X,pow_le_pow_left₀ (disp_pos _ _) p 2]
  have u := fiveMean (metric d) X (fun i => loss (H i) X) δ
    (fun i => Skew.nonneg _ X) (angled (c 0 1) hx).1 (fun i j => (angled (c i j) hx).2)
    (fun i j h w => plane (b i j h w) hx) one
  rw [metric_self, mv, (metric d).scale', hs_scale, cost_dot,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at u
  linarith only [u,sq_nonneg δ]

variable {d : ℕ} [NeZero d] {δ : ℝ}

theorem baseBound {B : Base d} (g : B.Inputs δ) :
    Bound B.powers (2^11*δ) := by
  have ab : Clean δ B.a B.b := ⟨g.order,g.orders 1,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ab.conj B.y
  have za : Near δ (ad B.y B.c) B.a := Near.ad_inv.mpr (B.back g.za)
  have ca : Residue.Close δ δ B.c B.a :=
    ⟨_,_,bc.conj B.y,(Near.refl _).mono g.pos,za.symm⟩
  have h := representatives ab bc ca g.ra g.rb g.cycle g.cd
  exact gapMean B.H B.powers (Base.markov_powers B) g.orders h
    (targets (a := B.a) (b := B.b) g.cycle g.cd bc.oy)

theorem sixBound {B : Six d} (g : B.Strong δ) :
    Bound B.powers (2^11*δ) := by
  have ab : Clean δ B.a B.b := ⟨g.oa,g.ob,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ⟨g.ob,g.oc,Or.inl ⟨g.bb,g.bc⟩⟩
  have ca : Clean δ B.c B.a := ⟨g.oc,g.oa,Or.inl ⟨g.cc,g.ca⟩⟩
  have h := representatives ab bc (ca.close g.oa.pos) g.ra g.rb g.cycle g.cd
  exact gapMean B.H B.powers (SixGap.markov_powers B) (SixGap.orders g) h
    (targets (a := B.a) (b := B.b) g.cycle g.cd bc.oy)

#print axioms baseBound
#print axioms sixBound
end
end MIPStar.Connes.Phase3Obstruction.Bend
