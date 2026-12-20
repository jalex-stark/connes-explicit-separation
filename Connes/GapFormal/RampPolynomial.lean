import Connes.GapFormal.RampTrace
import Connes.GapFormal.ScaleCertificate

/-! Polynomial approximation from below in eq:scalederivative. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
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

/-- Evaluate a polynomial with one extra monomial by functional calculus (eq:scalederivative). -/
lemma fc_cons {X : Op ι} (a : 0 ≤ X) (p : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    fc a (fun x => c*x^n+p x) = c • X^n + fc a p := by
  have e : (fun x => c*x^n+p x) = c • (id : ℝ → ℝ)^n+p := rfl
  rw [e,map_add,map_smul,map_pow,fc_id]

/-- The zero polynomial gives the zero operator (eq:scalederivative). -/
lemma fc_zero {X : Op ι} (a : 0 ≤ X) : fc a (fun _ => 0) = 0 := map_zero _

/-- Differentiate the trace of the polynomial primitive along the path (eq:scalederivative). -/
lemma poly_diff (d : HasDerivWithinAt G V (Ioi u) u) (r : Primitive p q) :
    HasDerivWithinAt (fun z => tr (fc (h z) p)) (tr (fc (h u) q * V)) (Ioi u) u := by
  induction r with
  | nil =>
    simp only [fc_zero,zero_mul,show tr (0:Op ι) = 0 by simp [tr]]
    exact hasDerivWithinAt_const ..
  | cons n c _ ih =>
    simp_rw [fc_cons,tr_add,tr_smul,add_mul,smul_mul_assoc,tr_add,tr_smul]
    exact (((trace_pow d n).const_mul c).add ih).congr_deriv (by ring)

omit [DecidableEq ι] in
/-- The trace of a continuous matrix path is continuous (eq:scalederivative). -/
lemma continuous_tr (c : Continuous G) : Continuous (fun z => tr (G z)) :=
  (traceC (ι := ι)).continuous.comp c

/-- The weighted polynomial trace is continuous including the endpoints (eq:scalederivative). -/
lemma poly_cont (c : Continuous G) (m : Continuous (fun z => radius z • G z))
    (r : Primitive p q) : Continuous (fun z => radius z * tr (fc (h z) p)) := by
  induction r with
  | nil =>
    simp only [fc_zero,show tr (0:Op ι) = 0 by simp [tr],mul_zero,continuous_const]
  | cons n a _ ih =>
    simp_rw [fc_cons,tr_add,tr_smul,mul_add]
    apply Continuous.add _ ih
    have l := continuous_tr (m.mul (c.pow n))
    simp_rw [mul_left_comm (radius _) a,← tr_smul (radius _),pow_succ',← smul_mul_assoc]
    exact continuous_const.mul l

#print axioms poly_diff
#print axioms poly_cont
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
