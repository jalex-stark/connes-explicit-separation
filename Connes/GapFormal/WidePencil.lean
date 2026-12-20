import Connes.GapFormal.WideStable

/-! costdirections.tex. A dense pencil through an arbitrary raw direction. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Correction (avg_nn avg_sum avg_eq exists_le_avg avg_univ avg_zero trim trim_size
  trim_mean trim_sub trim_le real_size ordered)
local notation "R" => (Fintype.card (V F) : ℝ)

/-- Parameterize directions on a pencil at a fixed nonzero parameter (sec:directions). -/
def turn (d : V F) {a : F} (k : a ≠ 0) : V F ≃ V F where
  toFun x := shift d x a
  invFun y := a⁻¹ • (y-d)
  left_inv x := by simp only [shift,add_sub_cancel_left,inv_smul_smul₀ k]
  right_inv y := by simp only [shift,smul_inv_smul₀ k,add_sub_cancel]

variable (S : Finset (V F)) (d : V F)

/-- Parameters of the pencil that fall in the retained set (sec:directions). -/
def hits (x : V F) : Finset F := univ.filter fun a => shift d x a ∈ S

/-- Bound the probability of landing in the retained directions allowing for zero
(sec:directions). -/
lemma chance (h : 13/1000*R ≤ #S) (a : F) :
    13/1000 - (if a = 0 then 13/1000 else 0) ≤
    (Pts).E (fun x => if shift d x a ∈ S then 1 else 0) := by
  by_cases k : a = 0
  · rw [if_pos k,sub_self]
    exact (Pts).nn fun _ => by split <;> norm_num
  rw [if_neg k,sub_zero]
  refine le_trans ?_ (uniform_equiv (turn d k) (fun y => if y ∈ S then 1 else 0)).ge
  rw [← avg_univ,Correction.avg,card_univ,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact (le_div_iff₀ (by positivity)).mpr h

/-- Choose a pencil through a given direction with more than 918 good parameters
(sec:directions). -/
theorem pencil (q : Fintype.card F = 2^18) (h : 13/1000*R ≤ #S) :
    ∃ x, 918 < #(hits S d x) := by
  by_contra! l
  have k := sum_le_sum (s:=univ) (fun a _ => chance S d h a)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,q,sum_ite_eq',if_pos (mem_univ _),
    ← Draw.sum] at k
  have j : (Pts).E (fun x => ∑ a : F, if shift d x a ∈ S then (1:ℝ) else 0) ≤ 918 := by
    refine le_trans ((Pts).mono (g:=fun _ => (918:ℝ)) fun x => ?_) (Draw.const ..).le
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change (#(hits S d x):ℝ) ≤ 918
    exact_mod_cast l x
  norm_num at k j
  linarith only [k,j]

#print axioms pencil
end MIPStar.GapFormal.ScalePrice.Wide
