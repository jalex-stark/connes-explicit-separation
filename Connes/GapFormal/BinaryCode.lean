import Connes.GapFormal.Prefix
import Connes.GapFormal.Budget
import Connes.Dinur.BridgeJoin.PowerGame

/-! Dinur/paper/inspection.tex and schedules.tex. Concrete binary instances.
Keep the index type definitionally equal to Bits b even for a symbolic b. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgeFiber BridgePath BridgeJoin
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {O F X Y : Type} {t b h r u c j q : ℕ}

/-- Arithmetic and decoder for one binary side (sec:inspect). -/
structure Side (X : Type) (b h r : ℕ) (a : X → ℕ) where
  gap : h < b
  fits : r ≤ b - h
  cap : r ≤ h
  depth : ∀ x, a x ≤ r
  word : ∀ x, Bits (a x)
  dec : Bits r → X
  hit : ∀ x w, leading (ZMod 2) (depth x) w = word x → dec w = x

/-- The two depths correspond to the two summands of the role type (sec:inspect). -/
def depth (t r : ℕ) : O ⊕ F → ℕ := Sum.elim (fun _ => t) (fun _ => r)

/-- Prefix allocation supplies the entire decoder interface (sec:inspect). -/
def makeSide (p : Prefix O F t r) (gap : h < b) (fits : r ≤ b - h) (cap : r ≤ h)
    (le : t ≤ r) : Side (O ⊕ F) b h r (depth t r) where
  gap := gap
  fits := fits
  cap := cap
  depth x := by cases x with
    | inl _ => exact le
    | inr _ => exact le_rfl
  word x := by cases x with
    | inl o => exact p.short o
    | inr z => exact p.long z
  dec := p.dec
  hit := by
    rintro (o|z) w hw
    · exact p.hit o w fun i _ => congrFun hw i
    · have he : w = p.long z := funext fun i => congrFun hw i
      rw [he]
      exact p.exact_hit z

namespace Side
variable {a : X → ℕ} {d : Y → ℕ} (P : Side X b h r a) (Q : Side Y c j q d)

/-- Apply the bridge's exact rank, incidence and fiber hypotheses (sec:inspect). -/
def code : Code X (ZMod 2) (Bits b) (Bits h) (Bits r) (fun x => Bits (a x)) where
  C x := leading _ (P.depth x)
  onto _ := leading_onto _ _
  b := P.word
  dec := P.dec
  hit := P.hit
  n := 2 ^ (b-h)
  large := one_lt_pow₀ (by decide) (Nat.sub_ne_zero_of_lt P.gap)
  enough := by rw [bits_card]; exact Nat.pow_le_pow_right (by decide) P.fits
  lower H i := fiber_lower_bits H i (bits_card b) (bits_card h) P.gap.le
  fits x := by
    rw [bits_card,bits_card]
    exact Nat.pow_le_pow_right (by decide) ((P.depth x).trans P.cap)

/-- Individual squared prices for flag changes (sec:inspect). -/
def coeff (b h : ℕ) (a : X → ℕ) (x : X) := Rates.ratio (a x) (b-h)

/-- Squared price of the missed comparison, including both rank costs (sec:inspect). -/
def joint (b c h j r q : ℕ) (a : X → ℕ) (d : Y → ℕ) (x : X) (y : Y) :=
  max (Rates.ratio (a x) h) (Rates.ratio (d y) j) /
    (Rates.survival r (b-h) * Rates.survival q (c-j))

/-- Identify the local coefficient of a concrete binary prefix (sec:inspect). -/
theorem coeff_eq : P.code.coeff = coeff b h a := by
  funext x
  simp [code, Code.coeff, coeff, Rates.ratio]

/-- Evaluate the joint charge of two binary codes at their specified widths (sec:inspect). -/
theorem charge_eq : P.code.charge Q.code = joint b c h j r q a d := by
  funext x y
  simp [Code.charge, Code.g, code, BridgeFourier.rate,
    joint, Rates.ratio, Rates.survival]

end Side
#print axioms makeSide
#print axioms Side.code
#print axioms Side.coeff_eq
#print axioms Side.charge_eq
end MIPStar.GapFormal.Affine
