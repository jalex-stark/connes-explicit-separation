import Connes.BlockBias.SaberRead
import Deprecated.Connes.Phase3Gap.ThinPeriod
import Deprecated.Connes.Phase3Gap.Sectors

/-! Separate the cost of recovering the missing rotation equation
from the cost of the remaining signs on that sector. -/
namespace MIPStar.Connes.Phase3Gap.Recenter
open BlockBias BlockBias.Saber Sectors Square Crest
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k} {X : Fin 20 → U d} {Y : Fin 20 → U k}

theorem balance (m : ∀ i, Step η Z Z (X i) (Y i)) (h : 0 ≤ η)
    (p : Rows (Bound Z η 13) X (-1)) :
    let V := X 1*X 1*X 1
    AtVec Z (79200*η) (V*V) 1 ∧ ∀ i, AtVec Z (79300*η) (X i*V) (V*X i) := by
  let V := X 1*X 1*X 1
  let W := Y 1*Y 1*Y 1
  have f := ThinPeriod.period m h p
  constructor
  · have b : Bound Z η 79116 (V*V) 1 := by simpa only [V,mul_assoc] using f.c0
    exact b.weaken (j := 79200) (by decide) h
  · intro i
    have e : Bound Z η 79116 (X i*V*(V*X i)⁻¹) 1 := by
      fin_cases i
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c1
      · have y : X 1*V*(V*X 1)⁻¹ = 1 := by
          have r : X 1*V = V*X 1 := by simp only [V,mul_assoc]
          rw [r,mul_inv_cancel]
        change Bound Z η 79116 (X 1*V*(V*X 1)⁻¹) 1
        rw [y]
        exact f.c2
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c3
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c4
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c5
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c6
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c7
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c8
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c9
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c10
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c11
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c12
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c13
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c14
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c15
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c16
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c17
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c18
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c19
      · simpa only [V,mul_inv_rev,mul_assoc] using f.c20
    have q : Moves Z η 3 V W := ((moves (m 1)).mul (moves (m 1))).mul (moves (m 1))
    exact (e.strip (q.mul (moves (m i)))).weaken (j := 79300) (by decide) h

theorem bill {x y : U d} (v : AtVec Z (fee η) x y) : Bound Z (fee η) 1 x y := by
  simpa only [Bound,Nat.cast_one,one_mul] using v

set_option maxHeartbeats 2400000 in
theorem restore_cycle (m : ∀ i, Step η Z Z (X i) (Y i)) (h : 0 ≤ η)
    (p : Rows (Bound Z η 13) X (-1)) (b : 31/64 ≤ size Z) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ i, Step (fee η) (echo S) (echo S) (lampFree X i) (lampFree Y i)) ∧
      Full (Bound (echo S) (fee η) 1) (lampFree X) (-1) := by
  let V := X 1*X 1*X 1
  let W := Y 1*Y 1*Y 1
  have v : Step (3*η) Z Z V W := by
    have g := ((m 1).comp (m 1)).comp (m 1)
    rw [show 3*η = η+η+η by ring]
    exact g
  have u := balance m h p
  obtain ⟨S,hs,w,a,c⟩ := cut h b v u.1
  refine ⟨S,hs,?_,?_⟩
  · intro i
    have e := w _ _ (m i) (u.2 i)
    unfold lampFree
    split
    · exact echo_step hs e ((Step.one S).mono (fee_nonneg h))
    · exact echo_step hs e e
  have valid : ∀ x y, Bound Z η 13 x y → AtVec S (fee η) x y := by
    intro x y t
    exact a x y (by simpa [Bound] using t)
  constructor
  · change Bound (echo S) (fee η) 1
      (link (X 10) (X 10) *
        link (X 3) (X 3) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c0))
  · change Bound (echo S) (fee η) 1
      (link (X 10) (X 10) *
        link (X 4) (X 4) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 3) (X 3))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c1))
  · change Bound (echo S) (fee η) 1
      (link (X 10) (X 10) *
        link (X 0) (X 0) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c2))
  · change Bound (echo S) (fee η) 1
      (link (X 9) 1 *
        link (X 16) (X 16) *
        (link (X 9) 1)⁻¹ *
        (link (X 16) (X 16))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact bill (original hs (valid _ _ p.c3))
  · change Bound (echo S) (fee η) 1
      (link (X 1) (X 1) *
        link (X 4) (X 4) *
        (link (X 1) (X 1))⁻¹ *
        (link (X 5) (X 5))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c4))
  · change Bound (echo S) (fee η) 1
      (link (X 8) (X 8) *
        link (X 3) (X 3) *
        (link (X 8) (X 8))⁻¹ *
        link (X 0) (X 0)) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c5))
  · change Bound (echo S) (fee η) 1
      (link (X 4) (X 4) *
        link (X 13) (X 13) *
        (link (X 4) (X 4))⁻¹ *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c6))
  · change Bound (echo S) (fee η) 1
      (link (X 16) (X 16) *
        link (X 16) (X 16) *
        link (X 16) (X 16) *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c7))
  · change Bound (echo S) (fee η) 1
      (link (X 0) (X 0) *
        link (X 0) (X 0) *
        link (X 0) (X 0) *
        (link (X 17) (X 17))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c8))
  · change Bound (echo S) (fee η) 1
      (link (X 17) (X 17) *
        link (X 16) (X 16) *
        link (X 17) (X 17) *
        (link (X 1) (X 1))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c9))
  · change Bound (echo S) (fee η) 1
      (link (X 1) (X 1) *
        link (X 1) (X 1) *
        link (X 1) (X 1)) 1
    simp only [link_mul]
    exact bill (unbias hs c)
  · change Bound (echo S) (fee η) 1
      (link (X 0) (X 0) *
        link (X 4) (X 4) *
        (link (X 0) (X 0))⁻¹ *
        (link (X 18) (X 18))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c10))
  · change Bound (echo S) (fee η) 1
      ((link (X 11) (X 11))⁻¹ *
        link (X 4) (X 4) *
        link (X 11) (X 11) *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c11))
  · change Bound (echo S) (fee η) 1
      (link (X 9) 1 *
        link (X 3) (X 3) *
        (link (X 9) 1)⁻¹ *
        (link (X 3) (X 3))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact bill (original hs (valid _ _ p.c12))
  · change Bound (echo S) (fee η) 1
      (link (X 9) 1 *
        link (X 4) (X 4) *
        (link (X 9) 1)⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul,inv_one,one_mul,mul_one,mul_inv_cancel]
    exact bill (original hs (valid _ _ p.c13))
  · change Bound (echo S) (fee η) 1
      (link (X 10) (X 10) *
        link (X 11) (X 11) *
        (link (X 10) (X 10))⁻¹ *
        (link (X 12) (X 12))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c14))
  · change Bound (echo S) (fee η) 1
      (link (X 8) (X 8) *
        link (X 7) (X 7) *
        (link (X 8) (X 8))⁻¹ *
        link (X 6) (X 6)) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c15))
  · change Bound (echo S) (fee η) 1
      (link (X 6) (X 6) *
        link (X 0) (X 0) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 0) (X 0))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c16))
  · change Bound (echo S) (fee η) 1
      (link (X 8) (X 8) *
        link (X 8) (X 8) *
        (link (X 1) (X 1))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c17))
  · change Bound (echo S) (fee η) 1
      (link (X 2) (X 2) *
        link (X 6) (X 6) *
        (link (X 2) (X 2))⁻¹ *
        (link (X 19) (X 19))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c18))
  · change Bound (echo S) (fee η) 1
      (link (X 8) (X 8) *
        link (X 2) (X 2) *
        (link (X 8) (X 8))⁻¹ *
        link (X 7) (X 7)) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c19))
  · change Bound (echo S) (fee η) 1
      (link (X 6) (X 6) *
        link (X 7) (X 7) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 7) (X 7))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c20))
  · change Bound (echo S) (fee η) 1
      (link (X 2) (X 2) *
        link (X 4) (X 4) *
        (link (X 2) (X 2))⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c21))
  · change Bound (echo S) (fee η) 1
      (link (X 6) (X 6) *
        link (X 4) (X 4) *
        (link (X 6) (X 6))⁻¹ *
        (link (X 4) (X 4))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c22))
  · change Bound (echo S) (fee η) 1
      ((link (X 11) (X 11))⁻¹ *
        (link (X 12) (X 12))⁻¹ *
        (link (X 5) (X 5))⁻¹ *
        (link (X 14) (X 14))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c23))
  · change Bound (echo S) (fee η) 1
      (link (X 14) (X 14) *
        link (X 11) (X 11) *
        link (X 12) (X 12)) 1
    simp only [link_mul]
    exact bill (unsigned hs (valid _ _ p.c24))
  · change Bound (echo S) (fee η) 1
      ((link (X 2) (X 2))⁻¹ *
        link (X 5) (X 5) *
        link (X 2) (X 2) *
        (link (X 13) (X 13))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c25))
  · change Bound (echo S) (fee η) 1
      ((link (X 13) (X 13))⁻¹ *
        link (X 9) 1 *
        link (X 13) (X 13) *
        (link (X 15) 1)⁻¹) 1
    simp only [link_inv,link_mul,inv_one,mul_one,inv_mul_cancel]
    exact bill (original hs (valid _ _ p.c26))
  · change Bound (echo S) (fee η) 1
      (link (X 15) 1 *
        (link (X 9) 1)⁻¹ *
        link (X 15) 1 *
        (link (X 9) 1)⁻¹) (-1)
    simp only [link_inv,link_mul,inv_one,mul_one]
    exact bill (marked hs (valid _ _ p.c27))
  · change Bound (echo S) (fee η) 1
      ((link (X 11) (X 11))⁻¹ *
        link (X 4) (X 4) *
        (link (X 18) (X 18))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c28))
  · change Bound (echo S) (fee η) 1
      (link (X 6) (X 6) *
        link (X 7) (X 7) *
        (link (X 19) (X 19))⁻¹) 1
    simp only [link_inv,link_mul]
    exact bill (unsigned hs (valid _ _ p.c29))

#print axioms restore_cycle
end
end MIPStar.Connes.Phase3Gap.Recenter
