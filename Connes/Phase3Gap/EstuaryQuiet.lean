import Connes.Phase3Gap.EstuaryPre

/-! Run the same signed reductions with a trivial sign after removing
the two charged lamp letters. The unweighted identity still uses a
kernel-checked free reduction. -/
namespace MIPStar.Connes.Phase3Gap.EstuaryQuiet
open Square Crest Fare BlockBias.Saber
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 1800000

def muted {n : ℕ} (X : Fin 20 → U n) (i : Fin 20) :=
  if i = 9 ∨ i = 15 then 1 else X i

def book (m : ∀ i, Moves Z η (LaneSaber.fee i) (X i) (Y i)) (p : 0 ≤ η) :
    Book X LaneSaber.fee where
  defect _ a v := Bound Z η a v 1
  base := Bound.same _ _ _
  mono h e := h.weaken e p
  inverse h := h.flip
  product := by
    intro a b f g u v h k
    rw [add_comm]
    exact h.prod k
  action := by
    intro z a f v h
    exact h.conjugate (Fare.path m z)

theorem steps (m : ∀ i, Moves Z η (LaneSaber.fee i) (X i) (Y i)) (p : 0 ≤ η) (i) :
    Moves Z η (LaneSaber.fee i) (muted X i) (muted Y i) := by
  simp only [muted]
  split
  · exact (Step.one _).mono (by positivity)
  · exact m i

theorem rows (h : RillSaber.Inputs (Bound Z η) X (-1)) (p : 0 ≤ η) :
    RillSaber.Inputs (Bound Z η) (muted X) 1 := by
  have comm (x : U d) (a : ℕ) : Bound Z η a (1*x*(1:U d)⁻¹*x⁻¹) 1 := by
    rw [inv_one,one_mul,mul_one,mul_inv_cancel]
    exact (Bound.same _ _ _).weaken (Nat.zero_le _) p
  constructor
  · exact h.c0
  · exact h.c1
  · exact h.c2
  · exact comm (X 16) 300
  · exact h.c4
  · exact h.c5
  · exact h.c6
  · exact h.c7
  · exact h.c8
  · exact h.c9
  · exact h.c10
  · exact h.c11
  · exact comm (X 3) 276
  · exact comm (X 4) 335
  · exact h.c14
  · exact h.c15
  · exact h.c16
  · exact h.c17
  · exact h.c18
  · exact h.c19
  · exact h.c20
  · exact h.c21
  · exact h.c22
  · exact h.c23
  · exact h.c24
  · exact h.c25
  · change Bound Z η 415 ((X 13)⁻¹ * (1:U d) * X 13 * (1:U d)⁻¹) 1
    rw [mul_one,inv_mul_cancel,inv_one,one_mul]
    exact (Bound.same _ _ _).weaken (by decide) p
  · change Bound Z η 632 ((1:U d) * (1:U d)⁻¹ * (1:U d) * (1:U d)⁻¹) 1
    rw [inv_one,mul_one,mul_one,mul_one]
    exact (Bound.same _ _ _).weaken (by decide) p
  · exact h.c28
  · exact h.c29

theorem both (m : ∀ i, Moves Z η (LaneSaber.fee i) (X i) (Y i)) (p : 0 ≤ η)
    (h : RillSaber.Inputs (Bound Z η) X (-1)) :
    EstuaryPre.Seed (Bound Z η) (restore X) (-1) ∧
    EstuaryPre.Seed (Bound Z η) (restore (muted X)) 1 :=
  ⟨EstuaryPre.derive X (weightedBook m p) (-1) (Bound Z η)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) h,
    EstuaryPre.derive (muted X) (book (steps m p) p) 1 (Bound Z η)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (rows h p)⟩

#print axioms rows
#print axioms both
end
end MIPStar.Connes.Phase3Gap.EstuaryQuiet
