import Connes.Dinur.BridgeJoin.Code
import Connes.Dinur.BridgeFiber.Positions
import Connes.GapFormal.Segment
import Connes.Dinur.BridgeJoin.PowerGame

/- Adapted from the draft Dinur/BridgeJoin/Widths.lean. -/
noncomputable section
namespace MIPStar.GapFormal.Affine

section
open MIPStar.Connes.Dinur MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! inspection.tex, sec:inspect and balanced.tex, eq:charges. Exact §2–3 constants for prefix
codes over arbitrary binary extension fields. The width hypotheses are arithmetic on
cardinalities. -/

open BridgeFiber
set_option maxHeartbeats 2000000
variable {X X' : Type} (D : Widths X) (E : Widths X')

/-- All affine positions allow arbitrary binary matrices (sec:inspect). -/
scoped instance lin (V W : Type) [AddCommGroup V] [AddCommGroup W] [Module (ZMod 2) V]
    [Module (ZMod 2) W] [Fintype V] [DecidableEq V] [Fintype W] :
    Fintype (V →ₗ[ZMod 2] W) :=
  Fintype.ofInjective (fun f : V →ₗ[ZMod 2] W => (f : V → W)) DFunLike.coe_injective

/-- Local squared change coefficient for a prefix of the given depth (sec:inspect). -/
def WidthsLocal (x : X) : ℝ := ((2 : ℝ)^(D.a x)-1)/(2^(D.b-D.h)-1)
/-- Probability that a nonzero frequency lies in the exposed prefix space (sec:inspect). -/
def WidthsInc (x : X) : ℝ := ((2 : ℝ)^(D.a x)-1)/(2^D.h-1)
/-- Lower bound on the probability that the prefix map has full rank (sec:inspect). -/
def WidthsRank : ℝ := 1-((2 : ℝ)^D.r-1)/2^(D.b-D.h)
/-- Larger incidence rate divided by both rank survival factors (sec:inspect). -/
def WidthsCharge (x : X) (y : X') : ℝ :=
  max (WidthsInc D x) (WidthsInc E y) / (WidthsRank D * WidthsRank E)

/-- The prefix words and the decoder specify the game. The disjointness condition follows from
the stated decoding equation (sec:inspect). -/
structure Encoding (D : Widths X) (K : Type) [Field K] [Fintype K] where
  size : Fintype.card K = 2^D.q
  cap : D.r ≤ D.h
  word : ∀ x, D.Head K x
  dec : D.Word K → X
  hit : ∀ x w, leading K (show D.a x/D.q ≤ D.r/D.q from
    Nat.div_le_div_right (D.depth x)) w = word x → dec w = x

namespace Encoding
variable {D : Widths X} {E : Widths X'} {K K' : Type}
  [Field K] [Fintype K] [DecidableEq K] [Field K'] [Fintype K'] [DecidableEq K']
  (p : Encoding D K) (q : Encoding E K')

/-- Use leading coordinates and the chosen prefix decoder for the affine code (sec:inspect). -/
def code : Code X K (D.Index K) (D.Exposed K) (D.Word K) (D.Head K) where
  C x := leading K (Nat.div_le_div_right (D.depth x))
  onto _ := leading_onto K _
  b := p.word
  dec := p.dec
  hit := p.hit
  n := 2 ^ (D.b - D.h)
  large := one_lt_pow₀ (by decide) (Nat.sub_ne_zero_of_lt D.gap)
  enough := by
    rw [show Fintype.card (D.Word K) = 2^D.r from card_coordinates K p.size D.qr]
    exact Nat.pow_le_pow_right (by decide) D.fits
  lower H i := fiber_lower_bits H i
    (card_coordinates K p.size D.qb) (card_coordinates K p.size D.qh) D.gap.le
  fits x := by
    rw [show Fintype.card (D.Head K x) = 2^D.a x from card_coordinates K p.size (D.qa x)]
    rw [show Fintype.card (D.Exposed K) = 2^D.h from card_coordinates K p.size D.qh]
    exact Nat.pow_le_pow_right (by decide) ((D.depth x).trans p.cap)

/-- The concrete local coefficient equals the width formula (sec:inspect). -/
theorem coeff : p.code.coeff = WidthsLocal D := by
  funext x
  have h : Fintype.card (D.Head K x) = 2^D.a x := card_coordinates K p.size (D.qa x)
  simp [Code.coeff, code, WidthsLocal,h]

/-- The code's rank bound uses exactly the prescribed dimensions (sec:inspect). -/
theorem rank : p.code.g = WidthsRank D := by
  have h : Fintype.card (D.Word K) = 2^D.r := card_coordinates K p.size D.qr
  simp [Code.g, code, WidthsRank,h]

omit [DecidableEq K] in
include p in
/-- Convert the Fourier incidence rate into a ratio of binary cardinalities (sec:inspect). -/
theorem incidence (x : X) :
    BridgeFourier.rate (D.Exposed K) (D.Head K x) = WidthsInc D x := by
  have h : Fintype.card (D.Head K x) = 2^D.a x := card_coordinates K p.size (D.qa x)
  have c : Fintype.card (D.Exposed K) = 2^D.h := card_coordinates K p.size D.qh
  simp [BridgeFourier.rate, WidthsInc, h,c]

/-- Recover the joint width charge for the two concrete codes (sec:inspect). -/
theorem charge : p.code.charge q.code = WidthsCharge D E := by
  funext x y
  rw [Code.charge, p.incidence, q.incidence, p.rank, q.rank]
  rfl

end Encoding

end

/-! Dinur/paper/schedules.tex. Allocate two depths in one binary tree.
Only cardinalities and prefix hits matter, so any allocation works. -/
section
open MIPStar.Connes.Dinur BridgeFiber BridgePath
open scoped Classical

/-- O ordinary prompts have t-bit prefixes. F extra prompts use distinct r-bit words outside
those cylinders. Unused words can be decoded arbitrarily (sec:schedules). -/
structure Prefix (O F : Type) (t r : ℕ) where
  short : O → Bits t
  long : F → Bits r
  dec : Bits r → O ⊕ F
  hit : ∀ o w, (∀ i : Fin t, ∀ h : t ≤ r, w (Fin.castLE h i) = short o i) →
    dec w = .inl o
  exact_hit : ∀ z, dec (long z) = .inr z

variable {O F : Type} {t r : ℕ}

/-- Prefix-free allocation from the two integer inequalities used in the binary schedule, with no
enumeration of a large codebook (sec:schedules). -/
theorem prefix_exists [Fintype O] [Fintype F] [Nonempty O] [Nonempty F]
    (hr : t ≤ r) (ho : Fintype.card O ≤ 2^t)
    (hf : Fintype.card F ≤ (2^t-Fintype.card O) * 2^(r-t)) :
    Nonempty (Prefix O F t r) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (ho.trans (bits_card t).ge)
  let R := {u : Bits t // u ∉ Set.range s}
  have hR : Fintype.card R = 2^t-Fintype.card O := by
    rw [show Fintype.card R = _ from Fintype.card_subtype_compl (fun x => x ∈ Set.range s)]
    rw [bits_card, show Fintype.card {x // x ∈ Set.range s} = Fintype.card O from
      Fintype.card_range s]
  have hc : Fintype.card F ≤ Fintype.card (R × Bits k) := by
    rw [Fintype.card_prod,hR,bits_card]
    simpa only [Nat.add_sub_cancel_left] using hf
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let z : F → Bits (t+k) := fun v => Fin.append (e v).1.1 (e v).2
  let head : Bits (t+k) → Bits t := fun w i => w (Fin.castAdd k i)
  have hhead (v : F) : head (z v) = (e v).1.1 := by
    funext i
    exact Fin.append_left _ _ i
  have hz : Function.Injective z := by
    intro a b h
    apply e.injective
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [← hhead, ← hhead, h]
    · funext i
      simpa only [z,Fin.append_right] using congrFun h (Fin.natAdd t i)
  let dec := fun w => if head w ∈ Set.range s then Sum.inl (Function.invFun s (head w))
    else Sum.inr (Function.invFun z w)
  refine ⟨⟨s,z,dec,?_,?_⟩⟩
  · intro o w he
    have hw : head w = s o := funext fun i => he i hr
    simp only [dec,hw,Set.mem_range_self,if_true,Function.leftInverse_invFun s.injective o]
  · intro v
    have hn : head (z v) ∉ Set.range s := by rw [hhead]; exact (e v).1.2
    simp only [dec,if_neg hn,Function.leftInverse_invFun hz v]

end

/-! Dinur/paper/inspection.tex and schedules.tex. Concrete binary instances.
Keep the index type definitionally equal to Bits b even for a symbolic b (sec:inspect). -/
section
open MIPStar.Connes.Dinur BridgeFiber BridgePath BridgeJoin
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {O F X Y : Type} {t b h r u c j q : ℕ}

/-- Arithmetic and decoder for one binary side. -/
structure Side (X : Type) (b h r : ℕ) (a : X → ℕ) where
  gap : h < b
  fits : r ≤ b - h
  cap : r ≤ h
  depth : ∀ x, a x ≤ r
  word : ∀ x, Bits (a x)
  dec : Bits r → X
  hit : ∀ x w, leading (ZMod 2) (depth x) w = word x → dec w = x

/-- The two depths correspond to the two summands of the role type. -/
def depth (t r : ℕ) : O ⊕ F → ℕ := Sum.elim (fun _ => t) (fun _ => r)

/-- Prefix allocation supplies the entire decoder interface. -/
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

/-- Apply the bridge's exact rank, incidence and fiber hypotheses. -/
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

/-- Individual squared prices for flag changes. -/
def coeff (b h : ℕ) (a : X → ℕ) (x : X) := Rates.ratio (a x) (b-h)

/-- Squared price of the missed comparison, including both rank costs. -/
def joint (b c h j r q : ℕ) (a : X → ℕ) (d : Y → ℕ) (x : X) (y : Y) :=
  max (Rates.ratio (a x) h) (Rates.ratio (d y) j) /
    (Rates.survival r (b-h) * Rates.survival q (c-j))

/-- Identify the local coefficient of a concrete binary prefix. -/
theorem coeff_eq : P.code.coeff = coeff b h a := by
  funext x
  simp [code, Code.coeff, coeff, Rates.ratio]

/-- Evaluate the joint charge of two binary codes at their specified widths. -/
theorem charge_eq : P.code.charge Q.code = joint b c h j r q a d := by
  funext x y
  simp [Code.charge, Code.g, code, BridgeFourier.rate,
    joint, Rates.ratio, Rates.survival]

end Side

end

end MIPStar.GapFormal.Affine
