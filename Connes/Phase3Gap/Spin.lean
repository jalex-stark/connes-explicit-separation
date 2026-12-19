import Connes.Phase3Gap.RushPeriod
import Connes.Phase3Gap.ExactSector
import Connes.BlockBias.SaberRead

/-! One price per input and per sign after passage to a common
sector of the approximate central involution. -/
namespace MIPStar.Connes.Phase3Gap.Spin
open Square Crest BlockBias BlockBias.Saber
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 32768
variable {G : Type} [Group G] {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

structure Inputs (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop where
  c0 : R 5888 ((X 10) * (X 3) * (X 10)⁻¹ * (X 0)⁻¹) 1
  c1 : R 5110 ((X 10) * (X 4) * (X 10)⁻¹ * (X 3)⁻¹) 1
  c2 : R 4667 ((X 10) * (X 0) * (X 10)⁻¹ * (X 13)⁻¹) 1
  c3 : R 4789 ((X 9) * (X 16) * (X 9)⁻¹ * (X 16)⁻¹) 1
  c4 : R 14686 ((X 1) * (X 4) * (X 1)⁻¹ * (X 5)⁻¹) 1
  c5 : R 15368 ((X 8) * (X 3) * (X 8)⁻¹ * (X 0)) 1
  c6 : R 6771 ((X 4) * (X 13) * (X 4)⁻¹ * (X 13)⁻¹) 1
  c7 : R 5201 ((X 16) * (X 16) * (X 16) * (X 0)⁻¹) 1
  c8 : R 5601 ((X 0) * (X 0) * (X 0) * (X 17)⁻¹) 1
  c9 : R 9631 ((X 17) * (X 16) * (X 17) * (X 1)⁻¹) 1
  c10 : R 2088045 ((X 1) * (X 1) * (X 1)) 1
  c11 : R 4445 ((X 0) * (X 4) * (X 0)⁻¹ * (X 18)⁻¹) 1
  c12 : R 5249 ((X 11)⁻¹ * (X 4) * (X 11) * (X 4)⁻¹) 1
  c13 : R 6016 ((X 9) * (X 3) * (X 9)⁻¹ * (X 3)⁻¹) 1
  c14 : R 5010 ((X 9) * (X 4) * (X 9)⁻¹ * (X 4)⁻¹) 1
  c15 : R 4556 ((X 10) * (X 11) * (X 10)⁻¹ * (X 12)⁻¹) 1
  c16 : R 14689 ((X 8) * (X 7) * (X 8)⁻¹ * (X 6)) 1
  c17 : R 4817 ((X 6) * (X 0) * (X 6)⁻¹ * (X 0)⁻¹) 1
  c18 : R 24831 ((X 8) * (X 8) * (X 1)⁻¹) 1
  c19 : R 25140 ((X 2) * (X 6) * (X 2)⁻¹ * (X 19)⁻¹) 1
  c20 : R 24944 ((X 8) * (X 2) * (X 8)⁻¹ * (X 7)) 1
  c21 : R 4567 ((X 6) * (X 7) * (X 6)⁻¹ * (X 7)⁻¹) 1
  c22 : R 25606 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c23 : R 4431 ((X 6) * (X 4) * (X 6)⁻¹ * (X 4)⁻¹) 1
  c24 : R 8376 ((X 11)⁻¹ * (X 12)⁻¹ * (X 5)⁻¹ * (X 14)⁻¹) 1
  c25 : R 5709 ((X 14) * (X 11) * (X 12)) 1
  c26 : R 26679 ((X 2)⁻¹ * (X 5) * (X 2) * (X 13)⁻¹) 1
  c27 : R 7487 ((X 13)⁻¹ * (X 9) * (X 13) * (X 15)⁻¹) 1
  c28 : R 10389 ((X 15) * (X 9)⁻¹ * (X 15) * (X 9)⁻¹) j
  c29 : R 4965 ((X 11)⁻¹ * (X 4) * (X 18)⁻¹) 1
  c30 : R 3976 ((X 6) * (X 7) * (X 19)⁻¹) 1

def fee : Fin 20 → ℕ
  | 0 => 188747
  | 1 => 943
  | 2 => 319373
  | 3 => 631852
  | 4 => 1579040
  | 5 => 1952867
  | 6 => 208635
  | 7 => 539873
  | 8 => 98597
  | 9 => 317919
  | 10 => 1654556
  | 11 => 3548950
  | 12 => 6863534
  | 13 => 3061353
  | 14 => 10428804
  | 15 => 6450421
  | 16 => 114509
  | 17 => 127906
  | 18 => 1961520
  | _ => 875169

theorem whole (m : ∀ i, Moves Z η (RushSaber.fee i) (X i) (Y i)) (h : 0 ≤ η)
    (p : RushSaber.Inputs (Bound Z η) X (-1)) (b : 499/1000 ≤ size Z) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ {a : ℕ} (x y : U d), Bound Z η a x y →
        Bound S η (ExactSector.bump (a+(a+2*996))) x y) ∧
      (∀ i, Moves (echo S) η (fee i) (lampFree X i) (lampFree Y i)) ∧
      Inputs (Bound (echo S) η) (lampFree X) (-1) := by
  let V := X 1*X 1*X 1
  let W := Y 1*Y 1*Y 1
  have mv : Moves Z η 996 V W := ((m 1).mul (m 1)).mul (m 1)
  have f := RushPeriod.bounds m h p
  have pv : Bound Z η 1470454 (V*V) 1 := by simpa only [V,mul_assoc] using f.c0
  obtain ⟨S,hs,w,a,c⟩ := ExactSector.crop h b mv pv
  refine ⟨S,hs,@a,?_,?_⟩
  · have st (i : Fin 20) : Moves S η (fee i) (X i) (Y i) := by
      fin_cases i
      · have e : Bound Z η 130812 (X 0*V*(V*X 0)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c1
        exact w _ _ (m 0) (e.strip (mv.mul (m 0)))
      · have y : X 1*V = V*X 1 := by simp only [V,mul_assoc]
        have e : Bound Z η 0 (X 1*V) (V*X 1) := by rw [y]; exact Bound.same _ _ _
        exact w _ _ (m 1) e
      · have e : Bound Z η 219834 (X 2*V*(V*X 2)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c3
        exact w _ _ (m 2) (e.strip (mv.mul (m 2)))
      · have e : Bound Z η 442574 (X 3*V*(V*X 3)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c4
        exact w _ _ (m 3) (e.strip (mv.mul (m 3)))
      · have e : Bound Z η 1109872 (X 4*V*(V*X 4)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c5
        exact w _ _ (m 4) (e.strip (mv.mul (m 4)))
      · have e : Bound Z η 1371938 (X 5*V*(V*X 5)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c6
        exact w _ _ (m 5) (e.strip (mv.mul (m 5)))
      · have e : Bound Z η 144798 (X 6*V*(V*X 6)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c7
        exact w _ _ (m 6) (e.strip (mv.mul (m 6)))
      · have e : Bound Z η 378084 (X 7*V*(V*X 7)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c8
        exact w _ _ (m 7) (e.strip (mv.mul (m 7)))
      · have e : Bound Z η 65442 (X 8*V*(V*X 8)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c9
        exact w _ _ (m 8) (e.strip (mv.mul (m 8)))
      · have e : Bound Z η 221778 (X 9*V*(V*X 9)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c10
        exact w _ _ (m 9) (e.strip (mv.mul (m 9)))
      · have e : Bound Z η 1163072 (X 10*V*(V*X 10)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c11
        exact w _ _ (m 10) (e.strip (mv.mul (m 10)))
      · have e : Bound Z η 2496988 (X 11*V*(V*X 11)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c12
        exact w _ _ (m 11) (e.strip (mv.mul (m 11)))
      · have e : Bound Z η 4831090 (X 12*V*(V*X 12)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c13
        exact w _ _ (m 12) (e.strip (mv.mul (m 12)))
      · have e : Bound Z η 2153490 (X 13*V*(V*X 13)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c14
        exact w _ _ (m 13) (e.strip (mv.mul (m 13)))
      · have e : Bound Z η 7341368 (X 14*V*(V*X 14)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c15
        exact w _ _ (m 14) (e.strip (mv.mul (m 14)))
      · have e : Bound Z η 4539606 (X 15*V*(V*X 15)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c16
        exact w _ _ (m 15) (e.strip (mv.mul (m 15)))
      · have e : Bound Z η 78532 (X 16*V*(V*X 16)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c17
        exact w _ _ (m 16) (e.strip (mv.mul (m 16)))
      · have e : Bound Z η 87490 (X 17*V*(V*X 17)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c18
        exact w _ _ (m 17) (e.strip (mv.mul (m 17)))
      · have e : Bound Z η 1379144 (X 18*V*(V*X 18)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c19
        exact w _ _ (m 18) (e.strip (mv.mul (m 18)))
      · have e : Bound Z η 614108 (X 19*V*(V*X 19)⁻¹) 1 := by
          simpa only [V,mul_inv_rev,mul_assoc] using f.c20
        exact w _ _ (m 19) (e.strip (mv.mul (m 19)))
    intro i
    unfold lampFree
    split
    · exact echo_step hs (st i) ((Step.one S).mono (by positivity))
    · exact echo_step hs (st i) (st i)
  constructor
  · change Bound (echo S) η 5888
      (link (X 10) (X 10) *
        link (X 3) (X 3) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c0)
  · change Bound (echo S) η 5110
      (link (X 10) (X 10) *
        link (X 4) (X 4) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 3) (X 3))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c1)
  · change Bound (echo S) η 4667
      (link (X 10) (X 10) *
        link (X 0) (X 0) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c2)
  · change Bound (echo S) η 4789
      (link (X 9) 1 *
        link (X 16) (X 16) *
        (link (X 9) 1)⁻¹ *
        (link (X 16) (X 16))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact original hs (a _ _ p.c3)
  · change Bound (echo S) η 14686
      (link (X 1) (X 1) *
        link (X 4) (X 4) *
        (link (X 1) (X 1))⁻¹ *
        (link (X 5) (X 5))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c4)
  · change Bound (echo S) η 15368
      (link (X 8) (X 8) *
        link (X 3) (X 3) *
        (link (X 8) (X 8))⁻¹ *
        link (X 0) (X 0)) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c5)
  · change Bound (echo S) η 6771
      (link (X 4) (X 4) *
        link (X 13) (X 13) *
        (link (X 4) (X 4))⁻¹ *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c6)
  · change Bound (echo S) η 5201
      (link (X 16) (X 16) *
        link (X 16) (X 16) *
        link (X 16) (X 16) *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c7)
  · change Bound (echo S) η 5601
      (link (X 0) (X 0) *
        link (X 0) (X 0) *
        link (X 0) (X 0) *
        (link (X 17) (X 17))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c8)
  · change Bound (echo S) η 9631
      (link (X 17) (X 17) *
        link (X 16) (X 16) *
        link (X 17) (X 17) *
        (link (X 1) (X 1))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c9)
  · change Bound (echo S) η 2088045
      (link (X 1) (X 1) *
        link (X 1) (X 1) *
        link (X 1) (X 1)) 1
    simp only [link_mul]
    exact unbias hs c
  · change Bound (echo S) η 4445
      (link (X 0) (X 0) *
        link (X 4) (X 4) *
        (link (X 0) (X 0))⁻¹ *
        (link (X 18) (X 18))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c10)
  · change Bound (echo S) η 5249
      ((link (X 11) (X 11))⁻¹ *
        link (X 4) (X 4) *
        link (X 11) (X 11) *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c11)
  · change Bound (echo S) η 6016
      (link (X 9) 1 *
        link (X 3) (X 3) *
        (link (X 9) 1)⁻¹ *
        (link (X 3) (X 3))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact original hs (a _ _ p.c12)
  · change Bound (echo S) η 5010
      (link (X 9) 1 *
        link (X 4) (X 4) *
        (link (X 9) 1)⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact original hs (a _ _ p.c13)
  · change Bound (echo S) η 4556
      (link (X 10) (X 10) *
        link (X 11) (X 11) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 12) (X 12))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c14)
  · change Bound (echo S) η 14689
      (link (X 8) (X 8) *
        link (X 7) (X 7) *
        (link (X 8) (X 8))⁻¹ *
        link (X 6) (X 6)) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c15)
  · change Bound (echo S) η 4817
      (link (X 6) (X 6) *
        link (X 0) (X 0) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c16)
  · change Bound (echo S) η 24831
      (link (X 8) (X 8) *
        link (X 8) (X 8) *
        (link (X 1) (X 1))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c17)
  · change Bound (echo S) η 25140
      (link (X 2) (X 2) *
        link (X 6) (X 6) *
        (link (X 2) (X 2))⁻¹ *
        (link (X 19) (X 19))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c18)
  · change Bound (echo S) η 24944
      (link (X 8) (X 8) *
        link (X 2) (X 2) *
        (link (X 8) (X 8))⁻¹ *
        link (X 7) (X 7)) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c19)
  · change Bound (echo S) η 4567
      (link (X 6) (X 6) *
        link (X 7) (X 7) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 7) (X 7))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c20)
  · change Bound (echo S) η 25606
      (link (X 2) (X 2) *
        link (X 4) (X 4) *
        (link (X 2) (X 2))⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c21)
  · change Bound (echo S) η 4431
      (link (X 6) (X 6) *
        link (X 4) (X 4) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c22)
  · change Bound (echo S) η 8376
      ((link (X 11) (X 11))⁻¹ *
        (link (X 12) (X 12))⁻¹ *
        (link (X 5) (X 5))⁻¹ *
        (link (X 14) (X 14))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c23)
  · change Bound (echo S) η 5709
      (link (X 14) (X 14) *
        link (X 11) (X 11) *
        link (X 12) (X 12)) 1
    simp only [link_mul]
    exact unsigned hs (a _ _ p.c24)
  · change Bound (echo S) η 26679
      ((link (X 2) (X 2))⁻¹ *
        link (X 5) (X 5) *
        link (X 2) (X 2) *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c25)
  · change Bound (echo S) η 7487
      ((link (X 13) (X 13))⁻¹ *
        link (X 9) 1 *
        link (X 13) (X 13) *
        (link (X 15) 1)⁻¹) 1
    simp only [link_inv,link_mul,inv_one,mul_one,inv_mul_cancel]
    exact original hs (a _ _ p.c26)
  · change Bound (echo S) η 10389
      (link (X 15) 1 *
        (link (X 9) 1)⁻¹ *
        link (X 15) 1 *
        (link (X 9) 1)⁻¹) (-1)
    simp only [link_inv,link_mul,inv_one,mul_one]
    exact marked hs (a _ _ p.c27)
  · change Bound (echo S) η 4965
      ((link (X 11) (X 11))⁻¹ *
        link (X 4) (X 4) *
        (link (X 18) (X 18))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c28)
  · change Bound (echo S) η 3976
      (link (X 6) (X 6) *
        link (X 7) (X 7) *
        (link (X 19) (X 19))⁻¹) 1
    simp only [link_inv,link_mul]
    exact unsigned hs (a _ _ p.c29)

theorem doubled (m : ∀ i, Moves Z η (RushSaber.fee i) (X i) (Y i)) (h : 0 ≤ η)
    (p : RushSaber.Inputs (Bound Z η) X (-1)) (b : 499/1000 ≤ size Z) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ i, Moves (echo S) η (fee i) (lampFree X i) (lampFree Y i)) ∧
      Inputs (Bound (echo S) η) (lampFree X) (-1) := by
  obtain ⟨S,t,_,hi,hj⟩ := whole m h p b
  exact ⟨S,t,hi,hj⟩

#print axioms whole
#print axioms doubled
end
end MIPStar.Connes.Phase3Gap.Spin
