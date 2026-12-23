import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.StackFactors
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.TraceRates
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Dinur/paper/costscaleprice.tex. The remaining local trace
inequality for the letter measurements of one player. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "C₁" => (Channel.variance (primary S))
open Fee Bill

/-- The integrated bound, linear in the four traces. The argument X is the positive square root,
with no mass normalization required (sec:scaleprice). -/
def TraceBound : Prop :=
  ∀ X : Op ι, 0 ≤ X → Bill.Paid (tr (X*X)) (tr (C₁*(X*X))) (energy S X)
    (tr (chargeOp m*tau S (X*X)))
end Grove

namespace Grove
open HS Channel Wire Leakage Decoder
variable {A F ι κ : Type} [Fintype A] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)

/-- Apply the two local trace estimates to the averaged residual data (sec:scaleprice). -/
theorem paid_average (p : TraceBound m) (q : TraceBound n) :
    Bill.Paid (res₂ v m n) (vW v M N m n) (energy₂ v M N m n) (charged v M N m n) := by
  have a := mean_paid (p _ (base_pos v n)) (q _ (base_pos (reverse v) m))
  rw [base_sq,base_sq,residual_average,input_average] at a
  exact a

omit [Field F] [DecidableEq F] in
/-- The actual batch disagreement is nonnegative (sec:scaleprice). -/
lemma batch_nn : 0 ≤ e.rawJ M N v :=
  Draw.nn _ fun _ => Draw.nn _ fun _ =>
    div_nonneg (add_nonneg (event_nn ..) (event_nn ..)) (by norm_num)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costscaleprice.tex. Failure cost from the single
local trace bound on each player's scan. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
open Fee

/-- Derive the two final prices for physical failure from the local trace bounds
(sec:scaleprice). -/
theorem price [CharP F 2] (q : Fintype.card F = 2^18)
    (a : TraceBound m) (b : TraceBound n)
    (u : mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
      qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawJ M N v)) (g : Design c e f) :
    fail₂ v m n ≤ W.wp*e.rawP M N v + W.wj*e.rawJ M N v := by
  have hp := ((vW_nn v M N m n).trans (vW_le v M N m n)).trans (variance_cap v e M N)
  have hj := batch_nn v (e:=e) M N
  have hw := nonneg_work v M N m n
  have hl := err_nn v M N m n
  have hx : 0 ≤ fail₂ v m n :=
    div_nonneg (add_nonneg (pair_nn _ m.failure_pos zero_le_one)
      (pair_nn _ zero_le_one n.failure_pos)) (by norm_num)
  have t := Bill.active_price hp hw hl hx (larger_active v g M N m n q)
    (cutoff v g M N m n q)
  exact Bill.feedback hp hj hw t (Bill.upper_bound hp hj (vW_nn v M N m n) hl hw
    (paid_average v M N m n a b) (failure_price v m n) (charge_price v M N m n u)
    (energy_price v M N m n))

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costscaleprice.tex. The exact terminal theorem from
one local trace statement and one independent cubic record game. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
open Grove Channel
variable [CharP F 2] (s : Fin 17 ↪ F)

/-- The single-player estimate before instantiating any batch (sec:scaleprice). -/
def LocalTrace : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)), TraceBound m

/-- Supply the decoder price from the local trace theorem and a compatible mask family
(sec:scaleprice). -/
theorem trace_price (q : Fintype.card F = 2^18) (h : LocalTrace s)
    (b : Bundle F) (k : Hash.Masks F) (hk : k.Fits b) : Priced s b := by
  intro ι κ _ _ _ _ M N m n v
  exact price v M N m n q (h _ ι M m) (h _ κ N n)
    (averaged_price v M N b s k hk) (design b s q)

end MIPStar.GapFormal.Dim17.Codes
end

/-! Integrating factor in Dinur/paper/costscaleprice.tex eq:scalederivative. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}
variable (h : ∀ z, 0 ≤ G z) {p q : ℝ → ℝ}

/-- Differentiate the boundary term on the interior of the scale interval (eq:scalederivative). -/
lemma boundary_diff (Z : ℝ → Op ι) (d : HasDerivWithinAt G
    (speed u • (G u - Z u)) (Ioi u) u) (a : 0 < u) (b : u < 1)
    (r : Primitive p q) :
    HasDerivWithinAt (boundary h p) (slope h q p Z u) (Ioi u) u := by
  apply (((dr a).hasDerivWithinAt.mul (poly_diff h d r)).const_mul
    (-powerRatio)).congr_deriv
  simp only [slope,Matrix.mul_smul,tr_smul]
  rw [show powerRatio = 5/37 by norm_num [powerRatio,t]]
  linear_combination (-5/37) * tr (fc (h u) q * (G u - Z u)) * rs a b

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex eq:scalederivative, integrated trace gain relative
to a continuous weighted majorant of the retained penalty. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}
variable (h : ∀ z, 0 ≤ G z) {p q : ℝ → ℝ}
open intervalIntegral

/-- The averaged cutoff path on [0,1], with Z the averaged spectral indicator. Neither a
continuous eigenbasis nor a commuting path is needed (eq:scalederivative). -/
structure Path (G Z : ℝ → Op ι) : Prop where
  cont : Continuous G
  weighted : Continuous (fun u => volumeWeight u • G u)
  radial : Continuous (fun u => radius u • G u)
  pos : ∀ u, 0 ≤ G u
  le : ∀ u, 0 ≤ u → G u ≤ 1
  hard : ∀ u, 0 ≤ Z u
  deriv : ∀ u ∈ Ioo (0:ℝ) 1,
    HasDerivWithinAt G (speed u • (G u - Z u)) (Ioi u) u

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. The spectral soft cutoff and the hard cutoff
together form a path, in arbitrary finite dimension. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}
variable {X : Op ι} (a : 0 ≤ X)

/-- The soft and hard spectral cutoffs satisfy the path conditions (sec:scaleprice). -/
theorem path_J : Path (J a) (hard a) :=
  ⟨cut_cont a,cut_w a _ continuous_w,cut_w a _ continuous_r,cut_nn a,
    fun _ => cut_le a,hard_nn a,fun _ z => cut_d a z.1 z.2⟩

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Averaging cutoffs in costscaleprice.tex, first at a point then
across all points. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

/-- Averages of admissible path pairs remain admissible (sec:scaleprice). -/
theorem bary_path (p : Draw A) {f g : A → ℝ → Op ι} (h : ∀ i, Path (f i) (g i)) :
    Path (bary p f) (bary p g) where
  cont := bary_cont p f fun i => (h i).cont
  weighted := bary_weight p f _ fun i => (h i).weighted
  radial := bary_weight p f _ fun i => (h i).radial
  pos u := mix_nn p.pos _ fun i => (h i).pos u
  le u l := mix_le p.pos p.total _ fun i => (h i).le u l
  hard u := mix_nn p.pos _ fun i => (h i).hard u
  deriv u k := bary_d p fun i => (h i).deriv u k

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Both integrands and
their exact relationship to the derivative of the boundary term. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open intervalIntegral
variable (m : Path G Z) {p q : ℝ → ℝ}

/-- Integrand from the soft cutoff in eq:scalederivative. -/
def softSide (m : Path G Z) (f : ℝ → ℝ) (u : ℝ) :=
  volumeWeight u * tr (fc (m.pos u) f)

/-- Integrand from the hard cutoff in eq:scalederivative. -/
def hardSide (m : Path G Z) (q : ℝ → ℝ) (u : ℝ) :=
  volumeWeight u * tr (Z u * fc (m.pos u) q)

/-- The order of the two matrices can be interchanged inside the trace.
This gives the sign of the difference in eq:scalederivative. -/
lemma slope_sub :
    slope m.pos q p Z = fun u => hardSide m q u - softSide m (eulerTerm p q) u := by
  funext u
  rw [slope,softSide,hardSide,eulerTerm,map_sub,map_mul,map_smul,fc_id,
    Matrix.mul_sub,tr_sub,tr_sub,tr_smul,rotate (Z u)]
  ring

/-- A polynomial derivative evaluated at the averaged soft cutoff is continuous
in eq:scalederivative. -/
lemma poly_test (r : Primitive p q) : Continuous (fun u => fc (m.pos u) q) := by
  induction r with
  | nil => simp only [fc_zero,continuous_const]
  | cons n a _ ih =>
    simp_rw [fc_cons]
    exact (continuous_const.smul (m.cont.pow n)).add ih

/-- Weighted continuity at the endpoints for the primitive in eq:scalederivative. -/
lemma weighted_poly (r : Primitive p q) :
    Continuous (fun u => volumeWeight u * tr (fc (m.pos u) p)) := by
  induction r with
  | nil =>
    simp only [fc_zero,show tr (0:Op ι) = 0 by simp [tr],mul_zero,continuous_const]
  | cons n a _ ih =>
    simp_rw [fc_cons,tr_add,tr_smul,mul_add]
    apply Continuous.add _ ih
    have l := continuous_tr (m.weighted.mul (m.cont.pow n))
    simp_rw [mul_left_comm (volumeWeight _) a,← tr_smul (volumeWeight _),
      pow_succ',← smul_mul_assoc]
    exact continuous_const.mul l

/-- Both polynomial terms of eq:scalederivative are integrable, even when the
hard projections jump. -/
theorem poly_terms (z : Regular Z) (r : Primitive p q) :
    IntervalIntegrable (softSide m (eulerTerm p q)) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m q) MeasureTheory.volume 0 1 := by
  refine ⟨Continuous.intervalIntegrable ?_ 0 1,z _ (poly_test m r)⟩
  have k := continuous_tr ((poly_test m r).mul m.weighted)
  simp only [Pi.mul_apply,Matrix.mul_smul,tr_smul] at k
  unfold softSide eulerTerm
  simp_rw [map_sub,map_mul,map_smul,fc_id,tr_sub,tr_smul,mul_sub,
    mul_left_comm (volumeWeight _) powerRatio]
  exact k.sub ((continuous_const (y := powerRatio)).mul (weighted_poly m r))

/-- Fundamental theorem of calculus for the polynomial case of eq:scalederivative,
with both vanishing boundary terms. -/
theorem poly_identity (z : Regular Z) (r : Primitive p q) :
    (∫ u in (0:ℝ)..1, softSide m (eulerTerm p q) u) =
    (∫ u in (0:ℝ)..1, hardSide m q u) := by
  obtain ⟨l,v⟩ := poly_terms m z r
  have s : IntervalIntegrable (slope m.pos q p Z) MeasureTheory.volume 0 1 := by
    rw [slope_sub m]
    exact v.sub l
  have a := integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (boundary_cont m.pos m.cont m.radial r).continuousOn
    (fun x hx => boundary_diff m.pos Z (m.deriv x hx) hx.1 hx.2 r) s
  rw [boundary_zero,slope_sub m,integral_sub v l] at a
  exact (sub_eq_zero.mp a).symm

end MIPStar.GapFormal.Dim17.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Trace errors without
commutation of the hard and soft averages. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

/-- First moments dominate the weighted error on the soft side of eq:scalederivative. -/
lemma soft_error (m : Path G Z) {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ ε*(1+powerRatio)*x)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |softSide m f u - softSide m g u| ≤
      ε * ((1+powerRatio) * (volumeWeight u * tr (G u))) := by
  have k := trace_error (v := id) (m.pos u) (m.le u hu.1) (zero_le_one : (0:Op ι) ≤ 1) h
  rw [fc_id,Matrix.one_mul,Matrix.one_mul,Matrix.one_mul] at k
  rw [softSide,softSide,← mul_sub,abs_mul,abs_of_nonneg (weight_nn hu)]
  exact (mul_le_mul_of_nonneg_left k (weight_nn hu)).trans_eq (by ring)

/-- The hard trace is the integrable control on the other side of eq:scalederivative. -/
lemma hard_error (m : Path G Z) {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ ε)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |hardSide m f u - hardSide m g u| ≤ ε * (volumeWeight u * tr (Z u)) := by
  have k := trace_error (v := 1) (ε := ε) (f := f) (g := g) (m.pos u) (m.le u hu.1)
    (m.hard u) (fun x hx => by simpa only [Pi.one_apply,mul_one] using h x hx)
  rw [map_one,Matrix.mul_one] at k
  rw [hardSide,hardSide,← mul_sub,abs_mul,abs_of_nonneg (weight_nn hu)]
  exact (mul_le_mul_of_nonneg_left k (weight_nn hu)).trans_eq (by ring)

end MIPStar.GapFormal.Dim17.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Integrated trace formula
at the exponent 74/5 for any continuous derivative of an anchored primitive. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open Filter
variable {A : Type} [Fintype A]

/-- Both first moments are integrable in eq:scalederivative, including the
weight on the soft side used for approximating the primitive. -/
lemma controls (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable
      (fun u => (1+powerRatio) * (volumeWeight u * tr (G u))) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (fun u => volumeWeight u * tr (Z u)) MeasureTheory.volume 0 1 := by
  have w := continuous_tr m.weighted
  simp only [tr_smul] at w
  have v := z (fun _ => 1) continuous_const
  simp only [Matrix.mul_one] at v
  exact ⟨(w.intervalIntegrable 0 1).const_mul _,v⟩

/-- Both integrals in eq:scalederivative exist and have the same value.
Uniform approximation applies to the derivative. Spectral order then controls
the trace errors by the two corresponding first moments. -/
theorem scale_terms (m : Path G Z) (z : Regular Z)
    {b q f : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x) :
    IntervalIntegrable (softSide m f) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m q) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, softSide m f u) = (∫ u in (0:ℝ)..1, hardSide m q u) := by
  choose p r k a using approximate_derivative c
  have t (i) := poly_terms m z (k i)
  obtain ⟨l,v⟩ := controls m z
  obtain ⟨li,lf⟩ := weighted_limit (fun i => (t i).1) l
    (fun i => soft_error m (euler_error (k i) c e h (a i)))
  obtain ⟨vi,vf⟩ := weighted_limit (fun i => (t i).2) v (fun i => hard_error m (a i))
  refine ⟨li,vi,tendsto_nhds_unique ?_ vf⟩
  exact lf.congr (fun i => poly_identity m z (k i))

end MIPStar.GapFormal.Dim17.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The formula for a
continuous penalty vanishing near zero and the decoder's retained penalty. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open Channel.Fee

/-- The scalar hypotheses with the paper's explicit potential imply the two
integrability assertions and the equality in eq:scalederivative. -/
theorem cutoff_terms (m : Path G Z) (z : Regular Z)
    {f : ℝ → ℝ} (c : ContinuousOn f (Icc (0:ℝ) 1))
    {η : ℝ} (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    IntervalIntegrable (softSide m f) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m (potentialSlope f)) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, softSide m f u) =
    (∫ u in (0:ℝ)..1, hardSide m (potentialSlope f) u) :=
  scale_terms m z (slope_cont c pos zero) (potential_integral c pos zero)
    (fun x _ => potential_equation pos zero x)

/-- The original trace identity with the explicit primitive of eq:scalederivative. -/
theorem cutoff_identity {G Z : ℝ → Op ι} (m : Path G Z) (z : Regular Z)
    {f : ℝ → ℝ} (c : ContinuousOn f (Icc (0:ℝ) 1))
    {η : ℝ} (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (fc (m.pos u) f)) =
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u * fc (m.pos u) (potentialSlope f))) :=
  (cutoff_terms m z c pos zero).2.2

/-- The identity eq:scalederivative for the actual decoder penalty. -/
theorem retained_identity (m : Path G Z) (z : Regular Z) :
    (∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u)) =
    (∫ u in (0:ℝ)..1, hardSide m (potentialSlope (retained ∘ affine)) u) :=
  cutoff_identity m z retained_cont.continuousOn (by norm_num : (0:ℝ) < 1/4) retained_zero

end MIPStar.GapFormal.Dim17.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The affine comparison
under the trace at the original four-piece penalty. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open intervalIntegral

/-- The sec:scaleprice score is the exact integrated trace of the target
affine test against the hard matrix. -/
lemma price_trace (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable (hardSide m priceSlope) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * score (G u)) =
      ∫ u in (0:ℝ)..1, hardSide m priceSlope u := by
  have p : Primitive pricePrimitive priceSlope := by
    have r := price_add Primitive.nil
    change Primitive (pricePrimitive + 0) (priceSlope + 0) at r
    simpa only [add_zero] using r
  have k : eulerTerm pricePrimitive priceSlope = Penalty.quadratic := by
    funext x
    change priceSlope x*x - powerRatio*pricePrimitive x = _
    rw [mul_comm (priceSlope x),price_equation]
  refine ⟨(poly_terms m z p).2,?_⟩
  simpa only [k,softSide,quad_trace] using poly_identity m z p

/-- Monotonicity under the trace requires only a positive hard matrix.
In particular, the two averages in eq:scalederivative need not commute. -/
lemma price_hard (m : Path G Z) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    hardSide m priceSlope u ≤ hardSide m (potentialSlope (retained ∘ affine)) u := by
  apply mul_le_mul_of_nonneg_left _ (weight_nn hu)
  refine HS.bound_right (fc_le (m.pos u) ?_) (m.hard u)
  intro i
  exact slope_price ⟨eig_nonneg (m.pos u) i,spectrum_upper (m.pos u) (m.le u hu.1) i⟩

/-- Apply the explicit identity and the three-piece secant comparison of
sec:scaleprice to both weighted integrals of the actual penalty. -/
theorem secant_trace (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable (fun u => volumeWeight u * reward (m.pos u)) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * score (G u)) ≤
      ∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u) := by
  obtain ⟨i,k⟩ := price_trace m z
  obtain ⟨a,b,_⟩ := cutoff_terms m z retained_cont.continuousOn
    (by norm_num : (0:ℝ) < 1/4) retained_zero
  refine ⟨a,?_⟩
  rw [k,retained_identity m z]
  exact integral_mono_on zero_le_one i b (price_hard m)

end MIPStar.GapFormal.Dim17.Grove.Ramp
end

/-! costreuse.tex eq:returnflow with costrest.tex retained penalty.
The right side of the static comparison is a quadratic form. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}
variable [Nonempty F] (S : Scan F ι)
open Fee

/-- Price operator P of the return argument. K is the source charge (eq:returnflow). -/
def priceOp (K : Op ι) := (1/(β-1)) • geo S K

/-- A positive charge gives a positive price operator (eq:returnflow). -/
lemma price_pos {K : Op ι} (h : 0 ≤ K) : 0 ≤ priceOp S K :=
  smul_nonneg (by norm_num [β]) (geo_pos S h)

/-- Write the normalized price as a multiple of the resolvent (eq:returnflow). -/
lemma price_eq (K : Op ι) : priceOp S K = (1/f₀) • resol S K := by
  rw [priceOp,geo,LinearMap.smul_apply,smul_smul]
  norm_num [f₀,β,lam,α,ν,Fee.d]

/-- Static quadratic cost of a cutoff against a price operator (eq:returnflow). -/
def digest (P X : Op ι) := β^2/(2*θ) * tr (P*X^2) + ce*β^2*energy S X

/-- Pointwise retained-penalty bound at all matrix contractions (eq:returnflow). -/
def Static (K : Op ι) : Prop :=
  ∀ (X : Op ι) (h : 0 ≤ X), X ≤ 1 → reward h ≤ digest S (priceOp S K) X

/-- The averaged pinching channel preserves continuity of paths (eq:returnflow). -/
lemma continuous_D (h : Continuous G) : Continuous (fun u => D S (G u)) := by
  unfold D mix HS.pinch
  exact continuous_finset_sum _ fun _ _ => continuous_const.smul
    (continuous_finset_sum _ fun _ _ => continuous_const.smul
      (continuous_finset_sum _ fun _ _ => (continuous_const.mul h).mul continuous_const))
variable {Z : ℝ → Op ι} (k : Path G Z)
include k

/-- The volume weighted square extends continuously (eq:returnflow). -/
lemma path_square : Continuous (fun u => volumeWeight u • (G u)^2) := by
  simp_rw [pow_two,← Matrix.smul_mul]
  exact k.weighted.mul k.cont

/-- The volume weighted quadratic score extends continuously (eq:returnflow). -/
lemma path_score : Continuous (fun u => volumeWeight u * score (G u)) := by
  simp_rw [score,mul_add,mul_left_comm (volumeWeight _) _ (tr _),← tr_smul (volumeWeight _)]
  exact (continuous_const.mul (continuous_tr k.weighted)).add
    (continuous_const.mul (continuous_tr (path_square k)))

/-- The volume weighted energy extends continuously (eq:returnflow). -/
lemma path_energy : Continuous (fun u => volumeWeight u * energy S (G u)) := by
  simp_rw [energy,mul_sub,← tr_smul,← Matrix.smul_mul]
  exact (continuous_tr (k.weighted.mul k.cont)).sub
    (continuous_tr (k.weighted.mul (continuous_D S k.cont)))

/-- The full weighted static cost extends continuously (eq:returnflow). -/
lemma path_digest (P : Op ι) :
    Continuous (fun u => volumeWeight u * digest S P (G u)) := by
  simp_rw [digest,mul_add,mul_left_comm (volumeWeight _) _ (tr _),
    mul_left_comm (volumeWeight _) _ (energy _ _),← tr_smul (volumeWeight _),← Matrix.mul_smul]
  exact (continuous_const.mul (continuous_tr (continuous_const.mul (path_square k)))).add
    (continuous_const.mul (path_energy S k))

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The exact retained
integral lies between the quadratic score and every static estimate. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open intervalIntegral

/-- The retained estimate passes to any integrable cost above the same penalty.
This is the application of eq:scalederivative to the actual line scan. -/
theorem retained_cost (m : Path G Z) (z : Regular Z) (ψ : ℝ → ℝ)
    (c : IntervalIntegrable (fun u => volumeWeight u * ψ u) MeasureTheory.volume 0 1)
    (r : ∀ u ∈ Icc (0:ℝ) 1, reward (m.pos u) ≤ ψ u) :
    (∫ u in (0:ℝ)..1, volumeWeight u * (score (G u) - ψ u)) ≤ 0 := by
  obtain ⟨v,k⟩ := secant_trace m z
  simp_rw [mul_sub]
  rw [integral_sub ((path_score m).intervalIntegrable 0 1) c,sub_nonpos]
  exact k.trans (integral_mono_on zero_le_one v c fun u hu =>
    mul_le_mul_of_nonneg_left (r u hu) (weight_nn hu))

end MIPStar.GapFormal.Dim17.Grove.Ramp
end
