import Connes.GapFormal.PriceFunctions

/-! Dinur/paper/costweighted.tex, geometric averages for Y and Y².
Use their two exact fixed point identities in the calculus of T. -/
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

open BridgeLift
namespace Joint
variable (j : Joint T U C V N E)

/-- Lift the scalar price recurrence to an operator identity (sec:weighted). -/
lemma P_eq :
    j.P = (1-α) • (Fee.s • T) + α • (1 - (1-T)^2) + α • ((1-T)*j.P*(1-T)) := by
  let t := eig j.tp
  have he : frac ∘ t =
      (1-α) • (Fee.s • t) + α • (1-(1-t)^2) + α • ((1-t)*(frac ∘ t)*(1-t)) := by
    funext i; exact recurrence_p (j.interval i)
  have e := congrArg (act j.tp) he
  simp only [map_add,map_smul,map_sub,map_one,map_mul,map_pow,t,act_eig] at e
  exact e

/-- Lift the scalar weight recurrence to an operator identity (sec:weighted). -/
lemma W_eq : j.W = (1-α) • (1 : Op ι) + α • (j.W*(1-T)) := by
  let t := eig j.tp
  have he : weight ∘ t =
      (1-α) • (1 : ι → ℝ) + α • ((weight ∘ t)*(1-t)) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Pi.mul_apply,
      Pi.sub_apply,Function.comp_apply]
    exact recurrence_w (j.interval i)
  have e := congrArg (act j.tp) he
  simp only [map_add,map_smul,map_sub,map_one,map_mul,t,act_eig] at e
  exact e

/-- Express the remaining price as an operator difference (sec:weighted). -/
lemma G_eq : j.G = Fee.c • T - (1-T)*j.P*(1-T) := by
  let t := eig j.tp
  have he : margin ∘ t = Fee.c • t - (1-t)*(frac ∘ t)*(1-t) := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.one_apply,
      Function.comp_apply,margin]
    ring
  have e := congrArg (act j.tp) he
  simp only [map_smul,map_sub,map_one,map_mul,t,act_eig] at e
  exact e

/-- The survival operator commutes with the weight (sec:weighted). -/
lemma W_comm : Commute (1-T) j.W := by
  let t := eig j.tp
  have he := congrArg (act j.tp) (mul_comm (1-t) (weight ∘ t))
  simp only [map_mul,map_sub,map_one,t,act_eig] at he
  exact he

/-- The survival operator commutes with the price (sec:weighted). -/
lemma P_comm : Commute (1-T) j.P := by
  let t := eig j.tp
  have he := congrArg (act j.tp) (mul_comm (1-t) (frac ∘ t))
  simp only [map_mul,map_sub,map_one,t,act_eig] at he
  exact he

#print axioms P_eq
#print axioms W_eq
#print axioms G_eq
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice
