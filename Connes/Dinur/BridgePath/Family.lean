import Connes.Dinur.BridgePath.Binary
import Connes.Dinur.BridgePath.MaskNumbers

/-! Binary mask families for the two 31-bit schedules and the fixed-width
construction. Each family gives a concrete finite law for the path bound. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge
open scoped MatrixOrder

structure Family (m K d : ℕ) where
  source : Source (Fin K) (Bits m)
  regular : source.Regular
  good : source.Good d
  charts : Charts source (dot m)

abbrev Labels (K : ℕ) := Fin K × Four

theorem labels_card (K : ℕ) : Fintype.card (Labels K) = 4*K := by
  change Fintype.card (Fin K × Four) = _
  rw [Fintype.card_prod, Fintype.card_fin, Four.card, mul_comm]

variable {m K d : ℕ}

theorem family_exists (hm : 2 ≤ m) (tail : Inspection.mask m K d) :
    Nonempty (Family m K d) := by
  have size : 3 ≤ Fintype.card (Bits m) := by
    rw [bits_card]
    exact le_trans (by decide : 3 ≤ (2 : ℕ)^2) (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨D,r,g,⟨C⟩⟩ := exists_charts (K := K) (d := d) (dot m) (dot_symm m) (dot_inj m)
    size (by rw [bits_card]; exact tail)
  exact ⟨⟨D,r,g,C⟩⟩

theorem schedule_families :
    Nonempty (Family 1176 3000 600) ∧ Nonempty (Family 132 160 40) ∧
    Nonempty (Family 59 96 32) ∧ Nonempty (Family 900000 1000000 200000) ∧
    Nonempty (Family 176 232 62) ∧ Nonempty (Family 56 96 33) ∧
    Nonempty (Family 78 104 29) ∧ Nonempty (Family 72 104 31) :=
  ⟨family_exists (by decide) first_binary, family_exists (by decide) Inspection.next_binary,
   family_exists (by decide) Inspection.final_binary, family_exists (by decide) first_mixed,
   family_exists (by decide) Inspection.next_mixed, family_exists (by decide) Inspection.final_mixed,
   family_exists (by decide) fixed_39, family_exists (by decide) fixed_36⟩

abbrev BinaryGrid (m K : ℕ) (A B : Type) :=
  Grid (Labels K) (Bits m) (Bits m) A B

def bias (K d : ℕ) : ℝ := max (1/3) (1 - 4 * (d : ℝ) / (3 * K))

namespace Family

variable [NeZero K] (W : Family m K d) {A B ι κ : Type}

def tests (C : BinaryGrid m K A B) : Tests (Labels K) A B :=
  W.charts.geometry.tests C

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {S : Board (Labels K) A B ι κ} {C : BinaryGrid m K A B}
  {x : ι × κ → ℂ} {y : Labels K → ι × κ → ℂ} {P a e₂ e₃ m₂ m₃ : ℝ}

/-- No label-geometry or spectral premises remain. The comparison events
are the concrete whole-character tests. A caller can also use a finer
table by applying Geometry.normalized_paths with the corresponding Agrees. -/
theorem bound (hp : 0 < P) (hq : P ≤ 1) (hx : BridgeJoin.sq x = P) (hd : 0 < d)
    (cost : Costs S x y (W.tests C) (a * Real.sqrt (1-P))
      (e₂ * Real.sqrt (1-P)) (e₃ * Real.sqrt (1-P))
      (m₂ * Real.sqrt (1-P)) (m₃ * Real.sqrt (1-P))) :
    BridgeJoin.sq (normalizeVec x) = 1 ∧
      S.cubeMean C (dot m) (normalizeVec x) unif ≤
        chordPrice a e₂ e₃ m₂ m₃ ^ 2 * ((1-P) / (P * (1-bias K d))) ∧
      S.swap.cubeMean C.swap (dot m) (normalizeVec x) unif ≤
        chordPrice a e₂ e₃ m₂ m₃ ^ 2 * ((1-P) / (P * (1-bias K d))) := by
  simpa only [Source.beta, Fintype.card_fin, bias] using
    W.charts.geometry.normalized_paths hp hq hx hd W.good (W.charts.geometry.passes C) cost

end Family

#print axioms family_exists
#print axioms schedule_families
#print axioms Family.bound
end MIPStar.Connes.Dinur.BridgePath
