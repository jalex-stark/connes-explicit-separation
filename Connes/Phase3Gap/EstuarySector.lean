import Connes.Phase3Gap.TidalSides
import Connes.Phase3Gap.Opposite
import Connes.Phase3Gap.ExactSector
import Connes.BlockBias.SaberRead

/-! One price per input and per sign after passage to a common
sector of the approximate central involution. -/
namespace MIPStar.Connes.Phase3Gap.EstuarySector
open Square Crest BlockBias BlockBias.Saber
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 32768
variable {G : Type} [Group G] {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

structure Inputs (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop where
  c0 : R 1591 ((X 10) * (X 3) * (X 10)⁻¹ * (X 0)⁻¹) 1
  c1 : R 1491 ((X 10) * (X 4) * (X 10)⁻¹ * (X 3)⁻¹) 1
  c2 : R 1426 ((X 10) * (X 0) * (X 10)⁻¹ * (X 13)⁻¹) 1
  c3 : R 1577 ((X 9) * (X 16) * (X 9)⁻¹ * (X 16)⁻¹) 1
  c4 : R 1562 ((X 1) * (X 4) * (X 1)⁻¹ * (X 5)⁻¹) 1
  c5 : R 1355 ((X 8) * (X 3) * (X 8)⁻¹ * (X 0)) 1
  c6 : R 1588 ((X 4) * (X 13) * (X 4)⁻¹ * (X 13)⁻¹) 1
  c7 : R 1693 ((X 16) * (X 16) * (X 16) * (X 0)⁻¹) 1
  c8 : R 1653 ((X 0) * (X 0) * (X 0) * (X 17)⁻¹) 1
  c9 : R 1798 ((X 17) * (X 16) * (X 17) * (X 1)⁻¹) 1
  c10 : R 419897 ((X 1) * (X 1) * (X 1)) 1
  c11 : R 1247 ((X 0) * (X 4) * (X 0)⁻¹ * (X 18)⁻¹) 1
  c12 : R 1321 ((X 11)⁻¹ * (X 4) * (X 11) * (X 4)⁻¹) 1
  c13 : R 1509 ((X 9) * (X 3) * (X 9)⁻¹ * (X 3)⁻¹) 1
  c14 : R 1676 ((X 9) * (X 4) * (X 9)⁻¹ * (X 4)⁻¹) 1
  c15 : R 1327 ((X 10) * (X 11) * (X 10)⁻¹ * (X 12)⁻¹) 1
  c16 : R 1315 ((X 8) * (X 7) * (X 8)⁻¹ * (X 6)) 1
  c17 : R 1361 ((X 6) * (X 0) * (X 6)⁻¹ * (X 0)⁻¹) 1
  c18 : R 1801 ((X 8) * (X 8) * (X 1)⁻¹) 1
  c19 : R 1898 ((X 2) * (X 6) * (X 2)⁻¹ * (X 19)⁻¹) 1
  c20 : R 1937 ((X 8) * (X 2) * (X 8)⁻¹ * (X 7)) 1
  c21 : R 1403 ((X 6) * (X 7) * (X 6)⁻¹ * (X 7)⁻¹) 1
  c22 : R 1954 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c23 : R 1230 ((X 6) * (X 4) * (X 6)⁻¹ * (X 4)⁻¹) 1
  c24 : R 1466 ((X 11)⁻¹ * (X 12)⁻¹ * (X 5)⁻¹ * (X 14)⁻¹) 1
  c25 : R 1219 ((X 14) * (X 11) * (X 12)) 1
  c26 : R 1866 ((X 2)⁻¹ * (X 5) * (X 2) * (X 13)⁻¹) 1
  c27 : R 1903 ((X 13)⁻¹ * (X 9) * (X 13) * (X 15)⁻¹) 1
  c28 : R 2520 ((X 15) * (X 9)⁻¹ * (X 15) * (X 9)⁻¹) j
  c29 : R 1278 ((X 11)⁻¹ * (X 4) * (X 18)⁻¹) 1
  c30 : R 1151 ((X 6) * (X 7) * (X 19)⁻¹) 1

def fee : Fin 20 → ℕ
  | 0 => 20528
  | 1 => 242
  | 2 => 84019
  | 3 => 35364
  | 4 => 316490
  | 5 => 319018
  | 6 => 75709
  | 7 => 90437
  | 8 => 6348
  | 9 => 77706
  | 10 => 94778
  | 11 => 677661
  | 12 => 869824
  | 13 => 557995
  | 14 => 1549723
  | 15 => 1196751
  | 16 => 40391
  | 17 => 64054
  | 18 => 359238
  | _ => 167569

theorem whole (m : ∀ i, Moves Z η (LaneSaber.fee i) (X i) (Y i)) (h : 0 ≤ η)
    (p : RillSaber.Inputs (Bound Z η) X (-1)) (b : 499/1000 ≤ size Z) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ {a : ℕ} (x y : U d), Bound Z η a x y →
        Bound S η (ExactSector.bump (a+(a+2*255))) x y) ∧
      (∃ B : Fin 20 → U k, ∀ i, Moves (echo S) η (fee i) (lampFree X i) (lampFree B i)) ∧
      Inputs (Bound (echo S) η) (lampFree X) (-1) := by
  let V := X 1*X 1*X 1
  let W := Y 1*Y 1*Y 1
  have mv : Moves Z η 255 V W := ((m 1).mul (m 1)).mul (m 1)
  have pv : Bound Z η 295702 (V*V) 1 := by
    simpa only [V,pow_succ,pow_zero,one_mul,mul_assoc] using Tidal.edge_period m p
  obtain ⟨S,hs,w,f,a,c⟩ := Opposite.select h b mv pv
  refine ⟨S,hs,@a,?_,?_⟩
  · have ok (i : Fin 20) : ∃ y, Moves S η (fee i) (X i) y := by
      fin_cases i
      · have e : Bound Z η 14400 (X 0*V) (V*X 0) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_ca m p
        exact ⟨Y 0, w _ _ (m 0) e⟩
      · have e : Bound Z η 0 (X 1*V) (V*X 1) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cr m p
        exact ⟨Y 1, w _ _ (m 1) e⟩
      · have e : Bound Z η 58984 (X 2*V) (V*X 2) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_ct m p
        exact ⟨Y 2, w _ _ (m 2) e⟩
      · have e : Bound Z η 24770 (X 3*V) (V*X 3) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_vb m p
        exact ⟨Y 3, w _ _ (m 3) e⟩
      · have e : Bound Z η 222814 (X 4*V) (V*X 4) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cc m p
        exact ⟨Y 4, w _ _ (m 4) e⟩
      · have e : Bound Z η 224468 (X 5*V) (V*X 5) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cd m p
        exact ⟨Y 5, w _ _ (m 5) e⟩
      · have e : Bound Z η 53250 (X 6*V) (V*X 6) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cu m p
        exact ⟨Y 6, w _ _ (m 6) e⟩
      · have e : Bound Z η 63632 (X 7*V) (V*X 7) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_vp m p
        exact ⟨Y 7, w _ _ (m 7) e⟩
      · have e : Bound Z η 4386 (X 8*V) (V*X 8) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cq m p
        exact ⟨Y 8, w _ _ (m 8) e⟩
      · have e : Bound Z η 54666 (X 9*V) (V*X 9) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cz m p
        exact ⟨Y 9, w _ _ (m 9) e⟩
      · have e : Bound Z η 66179 (X 10*V) (V⁻¹*X 10) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cn m p
        exact f _ _ (m 10) e
      · have e : Bound Z η 477128 (X 11*V) (V*X 11) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_vm m p
        exact ⟨Y 11, w _ _ (m 11) e⟩
      · have e : Bound Z η 612440 (X 12*V) (V*X 12) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_ch m p
        exact ⟨Y 12, w _ _ (m 12) e⟩
      · have e : Bound Z η 392820 (X 13*V) (V*X 13) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cl m p
        exact ⟨Y 13, w _ _ (m 13) e⟩
      · have e : Bound Z η 1091154 (X 14*V) (V*X 14) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_vj m p
        exact ⟨Y 14, w _ _ (m 14) e⟩
      · have e : Bound Z η 842556 (X 15*V) (V*X 15) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_vf m p
        exact ⟨Y 15, w _ _ (m 15) e⟩
      · have e : Bound Z η 28388 (X 16*V) (V*X 16) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_cs m p
        exact ⟨Y 16, w _ _ (m 16) e⟩
      · have e : Bound Z η 44916 (X 17*V) (V*X 17) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_vi m p
        exact ⟨Y 17, w _ _ (m 17) e⟩
      · have e : Bound Z η 252898 (X 18*V) (V*X 18) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_vg m p
        exact ⟨Y 18, w _ _ (m 18) e⟩
      · have e : Bound Z η 117920 (X 19*V) (V*X 19) := by
          simpa only [V,pow_succ,pow_zero,one_mul,_root_.mul_inv_rev,mul_assoc] using Tidal.edge_vx m p
        exact ⟨Y 19, w _ _ (m 19) e⟩
    choose B st using ok
    refine ⟨B,?_⟩
    intro i
    unfold lampFree
    split
    · exact echo_step hs (st i) ((Step.one S).mono (by positivity))
    · exact echo_step hs (st i) (st i)
  constructor
  · change Bound (echo S) η 1591
      (link (X 10) (X 10) *
        link (X 3) (X 3) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c0)
  · change Bound (echo S) η 1491
      (link (X 10) (X 10) *
        link (X 4) (X 4) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 3) (X 3))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c1)
  · change Bound (echo S) η 1426
      (link (X 10) (X 10) *
        link (X 0) (X 0) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c2)
  · change Bound (echo S) η 1577
      (link (X 9) 1 *
        link (X 16) (X 16) *
        (link (X 9) 1)⁻¹ *
        (link (X 16) (X 16))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact original hs (a _ _ p.c3)
  · change Bound (echo S) η 1562
      (link (X 1) (X 1) *
        link (X 4) (X 4) *
        (link (X 1) (X 1))⁻¹ *
        (link (X 5) (X 5))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c4)
  · change Bound (echo S) η 1355
      (link (X 8) (X 8) *
        link (X 3) (X 3) *
        (link (X 8) (X 8))⁻¹ *
        link (X 0) (X 0)) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c5)
  · change Bound (echo S) η 1588
      (link (X 4) (X 4) *
        link (X 13) (X 13) *
        (link (X 4) (X 4))⁻¹ *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c6)
  · change Bound (echo S) η 1693
      (link (X 16) (X 16) *
        link (X 16) (X 16) *
        link (X 16) (X 16) *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c7)
  · change Bound (echo S) η 1653
      (link (X 0) (X 0) *
        link (X 0) (X 0) *
        link (X 0) (X 0) *
        (link (X 17) (X 17))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c8)
  · change Bound (echo S) η 1798
      (link (X 17) (X 17) *
        link (X 16) (X 16) *
        link (X 17) (X 17) *
        (link (X 1) (X 1))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c9)
  · change Bound (echo S) η 419897
      (link (X 1) (X 1) *
        link (X 1) (X 1) *
        link (X 1) (X 1)) 1
    simp only [link_mul]
    exact unbias hs c
  · change Bound (echo S) η 1247
      (link (X 0) (X 0) *
        link (X 4) (X 4) *
        (link (X 0) (X 0))⁻¹ *
        (link (X 18) (X 18))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c10)
  · change Bound (echo S) η 1321
      ((link (X 11) (X 11))⁻¹ *
        link (X 4) (X 4) *
        link (X 11) (X 11) *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c11)
  · change Bound (echo S) η 1509
      (link (X 9) 1 *
        link (X 3) (X 3) *
        (link (X 9) 1)⁻¹ *
        (link (X 3) (X 3))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact original hs (a _ _ p.c12)
  · change Bound (echo S) η 1676
      (link (X 9) 1 *
        link (X 4) (X 4) *
        (link (X 9) 1)⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact original hs (a _ _ p.c13)
  · change Bound (echo S) η 1327
      (link (X 10) (X 10) *
        link (X 11) (X 11) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 12) (X 12))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c14)
  · change Bound (echo S) η 1315
      (link (X 8) (X 8) *
        link (X 7) (X 7) *
        (link (X 8) (X 8))⁻¹ *
        link (X 6) (X 6)) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c15)
  · change Bound (echo S) η 1361
      (link (X 6) (X 6) *
        link (X 0) (X 0) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c16)
  · change Bound (echo S) η 1801
      (link (X 8) (X 8) *
        link (X 8) (X 8) *
        (link (X 1) (X 1))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c17)
  · change Bound (echo S) η 1898
      (link (X 2) (X 2) *
        link (X 6) (X 6) *
        (link (X 2) (X 2))⁻¹ *
        (link (X 19) (X 19))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c18)
  · change Bound (echo S) η 1937
      (link (X 8) (X 8) *
        link (X 2) (X 2) *
        (link (X 8) (X 8))⁻¹ *
        link (X 7) (X 7)) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c19)
  · change Bound (echo S) η 1403
      (link (X 6) (X 6) *
        link (X 7) (X 7) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 7) (X 7))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c20)
  · change Bound (echo S) η 1954
      (link (X 2) (X 2) *
        link (X 4) (X 4) *
        (link (X 2) (X 2))⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c21)
  · change Bound (echo S) η 1230
      (link (X 6) (X 6) *
        link (X 4) (X 4) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c22)
  · change Bound (echo S) η 1466
      ((link (X 11) (X 11))⁻¹ *
        (link (X 12) (X 12))⁻¹ *
        (link (X 5) (X 5))⁻¹ *
        (link (X 14) (X 14))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c23)
  · change Bound (echo S) η 1219
      (link (X 14) (X 14) *
        link (X 11) (X 11) *
        link (X 12) (X 12)) 1
    simp only [link_mul]
    exact unsigned hs (a _ _ p.c24)
  · change Bound (echo S) η 1866
      ((link (X 2) (X 2))⁻¹ *
        link (X 5) (X 5) *
        link (X 2) (X 2) *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c25)
  · change Bound (echo S) η 1903
      ((link (X 13) (X 13))⁻¹ *
        link (X 9) 1 *
        link (X 13) (X 13) *
        (link (X 15) 1)⁻¹) 1
    simp only [link_inv,link_mul,inv_one,mul_one,inv_mul_cancel]
    exact original hs (a _ _ p.c26)
  · change Bound (echo S) η 2520
      (link (X 15) 1 *
        (link (X 9) 1)⁻¹ *
        link (X 15) 1 *
        (link (X 9) 1)⁻¹) (-1)
    simp only [link_inv,link_mul,inv_one,mul_one]
    exact marked hs (a _ _ p.c27)
  · change Bound (echo S) η 1278
      ((link (X 11) (X 11))⁻¹ *
        link (X 4) (X 4) *
        (link (X 18) (X 18))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c28)
  · change Bound (echo S) η 1151
      (link (X 6) (X 6) *
        link (X 7) (X 7) *
        (link (X 19) (X 19))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c29)

#print axioms whole
end
end MIPStar.Connes.Phase3Gap.EstuarySector
