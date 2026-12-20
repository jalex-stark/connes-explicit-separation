import Connes.GapFormal.RetainedSquare

/-! Dinur/paper/costweighted.tex eq:bothprice. The inverse of
e(t) = 1−(1−t)² may take any nonnegative value on its kernel. Choose
100 there so the remaining scalar test also covers arbitrary j at t=0. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

open Fee
variable [DecidableEq ι]

variable {T U C V N E : Op ι}

namespace Fee
/-- Invert the spectral edge and choose the finite value 100 on its kernel (eq:bothprice). -/
def cap (t : ℝ) := if t = 0 then 100 else (edge t)⁻¹
/-- Coefficient charged for the inverse edge term (eq:bothprice). -/
def rateZ := 4*(η-g)/η^2

/-- The edge is positive away from zero in the test interval (eq:bothprice). -/
lemma edge_pos {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1+ε)) (hn : t ≠ 0) : 0 < edge t := by
  rw [edge,show 1-(1-t)^2 = t*(2-t) by ring]
  exact mul_pos (lt_of_le_of_ne h.1 (Ne.symm hn)) (by linarith only [h.2,eps_lt])

/-- The chosen inverse satisfies the edge inequality also at zero (eq:bothprice). -/
lemma cap_ok {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1+ε)) :
    cap t*edge t*cap t ≤ cap t := by
  by_cases e : t = 0
  · subst t; norm_num [cap,edge]
  rw [cap,if_neg e,inv_mul_cancel₀ (edge_pos h e).ne',one_mul]

/-- The inverse edge coefficient is nonnegative (eq:bothprice). -/
lemma rateZ_nn : 0 ≤ rateZ := by norm_num [rateZ,η,g]
/-- The reserved credit is at most the allowed fraction (eq:bothprice). -/
lemma gap_nn : 0 ≤ η-g := by norm_num [η,g]
end Fee

/-- Absorb a sandwich by a positive operator under the stated bound (eq:bothprice). -/
lemma absorb {B : Op ι} (h : 0 ≤ C) (g : Bᴴ = B) (e : B*C*B ≤ B) :
    C*B*C ≤ C := by
  have a := sand_nn h (1-B*C)
  have b := HS.push_le e C
  rw [h.posSemidef.isHermitian.eq] at b
  rw [conjTranspose_sub,conjTranspose_mul,g,h.posSemidef.isHermitian.eq,conjTranspose_one] at a
  rw [← sub_nonneg]
  convert add_nonneg a (sub_nonneg.mpr b) using 1
  noncomm_ring

namespace Joint
open BridgeLift
variable (j : Joint T U C V N E)

/-- Apply the extended edge inverse to the mixed loss (eq:bothprice). -/
def capOp := act j.tp (cap ∘ eig j.tp)

/-- The extended inverse is Hermitian (eq:bothprice). -/
lemma cap_star : j.capOpᴴ = j.capOp := act_hermitian j.tp _

/-- The extended edge inverse satisfies the operator edge inequality (eq:bothprice). -/
lemma cap_edge :
    j.capOp*(1-(1-T)^2)*j.capOp ≤ j.capOp := by
  let t := eig j.tp
  have h : (cap ∘ t)*(1-(1-t)^2)*(cap ∘ t) ≤ cap ∘ t :=
    fun i => cap_ok (j.interval i)
  have e := act_mono j.tp h
  simp only [map_mul,map_sub,map_one,map_pow,t,act_eig] at e
  exact e

/-- The variance sandwich by the extended inverse is bounded by the variance (eq:bothprice). -/
lemma cap_C : C*j.capOp*C ≤ C := by
  have e := HS.push_le j.upper j.capOp
  rw [j.cap_star] at e
  exact absorb j.cp j.cap_star (e.trans j.cap_edge)

/-- Pay for the inverse edge term from the unused variance (eq:bothprice). -/
theorem pay_cap : rateZ • (Z C*j.capOp*Z C) ≤ (η-g) • C := by
  simp only [Z,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [show rateZ * (η/2*(η/2)) = η-g by norm_num [rateZ,η,g]]
  exact smul_le_smul_of_nonneg_left j.cap_C Fee.gap_nn

#print axioms cap_edge
#print axioms pay_cap
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice
