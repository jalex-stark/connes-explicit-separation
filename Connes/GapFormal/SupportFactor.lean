import Connes.GapFormal.SchurCompression

/-! Dinur/paper/costgrove.tex, support inverse in the opposite
mean bound. Factor a dominated effect through the positive square root. -/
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

open BridgeLift
variable {X Y W : Op ι}

/-- A dominated positive operator vanishes off the support of the larger operator (sec:grove). -/
lemma supported (w : 0 ≤ W) {c : ℝ} (k : W ≤ c • X)
    (g : X*Y*X = X) : W*Y*X = W := by
  let U := 1 - Y*X
  have e : X*U = 0 := by rw [show U = _ from rfl,Matrix.mul_sub,
    Matrix.mul_one,← Matrix.mul_assoc,g,sub_self]
  have f : root w * U = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,root_star,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,root_sq]
    refine le_antisymm ((push_le k U).trans_eq ?_) (sand_nn w U)
    rw [Matrix.mul_assoc,Matrix.smul_mul,e,smul_zero,Matrix.mul_zero]
  have d : W*U = 0 := by rw [← root_sq w,Matrix.mul_assoc,f,Matrix.mul_zero]
  rw [show U = 1-Y*X from rfl,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,
    ← Matrix.mul_assoc] at d
  exact d.symm

/-- Construct a Hermitian generalized inverse for a positive operator (sec:grove). -/
lemma generalized (h : 0 ≤ X) :
    ∃ Y : Op ι, Yᴴ = Y ∧ X*Y*X = X ∧ Y*X*Y = Y := by
  let Y := act h (fun i => (eig h i)⁻¹)
  refine ⟨Y,act_hermitian _ _,?_⟩
  have e : act h (eig h) * Y * act h (eig h) = act h (eig h) ∧
      Y * act h (eig h) * Y = Y := by
    unfold Y
    simp only [← map_mul]
    constructor <;> apply congrArg <;> funext i <;>
      simp only [Pi.mul_apply] <;> field_simp
  rwa [act_eig] at e

/-- Factor through the positive square root while controlling the second factor (sec:grove). -/
theorem factor (h : 0 ≤ X) (w : 0 ≤ W) (k : W ≤ (2:ℝ) • X) :
    ∃ V : Op ι, root h * V = W ∧ Vᴴ * V ≤ (2:ℝ) • W := by
  obtain ⟨Y,e,l,r⟩ := generalized h
  have g := congrArg Matrix.conjTranspose (supported w k l)
  simp only [conjTranspose_mul,e,h.posSemidef.isHermitian.eq,w.posSemidef.isHermitian.eq] at g
  refine ⟨root h*Y*W,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,root_sq,Matrix.mul_assoc]
    exact g
  have u := compress_order w k (Y:=(1/2:ℝ) • Y)
    (by rw [conjTranspose_smul,star_trivial,e])
    (by simp only [Matrix.smul_mul,Matrix.mul_smul,r]; module)
  have t := smul_le_smul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at t
  rw [conjTranspose_mul,conjTranspose_mul,e,root_star,w.posSemidef.isHermitian.eq]
  simp only [Matrix.mul_assoc] at t ⊢
  rw [← Matrix.mul_assoc (root h) (root h),root_sq,
    ← Matrix.mul_assoc X Y,← Matrix.mul_assoc Y (X*Y),
    ← Matrix.mul_assoc Y X,r]
  exact t

#print axioms generalized
#print axioms factor
end Grove
end MIPStar.GapFormal.ScalePrice
