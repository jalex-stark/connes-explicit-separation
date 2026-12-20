import Connes.GapFormal.WidePencil
import Connes.GapFormal.RestoreLift

/-! costdirections.tex. Restore every direction by two applications of interpolation. -/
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

/-- Require degree at most 459 on each translate of a direction (sec:directions). -/
def good (f : FunctionOn F) (d : V F) :=
  ∀ y : V F, Degree 459 (fun t : F => f (shift y d t))

/-- Only restrictions to affine lines will be queried, including coordinate lines
(sec:directions). -/
def Legal (f : FunctionOn F) := ∀ d, good f d
/-- Functions satisfying the raw degree constraint on every line (sec:directions). -/
abbrev Label (F : Type) [Field F] := { f : FunctionOn F // Legal f }

variable (q : Fintype.card F = 2^18) (f : FunctionOn F)

omit [Fintype F] in
/-- Multiplication by a field constant has degree at most one (sec:directions). -/
lemma linear (a : F) : Degree 1 (fun x => x*a) :=
  Degree.identity.mul (Degree.const 0 _)

include q in
/-- The difference of two good directions gives a degree 918 path (sec:directions). -/
lemma diff_path {u v : V F} (h : good f u) (k : good f v) (z : V F) (a : F) :
    Degree 918 (fun r : F => f (z+(r*a) • (v-u))) := by
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (459+1)) ≤ Fintype.card F by rw [Fintype.card_fin,q]; norm_num)
  let w (r b : F) := f (shift (shift z v (r*a)) u b)
  have J (b : F) : Degree 459 (fun r => w r b) := by
    simp only [w,other z v]
    exact (k (shift z u b)).compose (linear a)
  have Q := Degree.step E w _ (fun r => h (shift z v (r*a))) (linear (-a)) J
  simpa only [w,shift,mul_neg,neg_smul,smul_add,smul_neg,sub_eq_add_neg,add_assoc] using Q

include q in
/-- Recover the degree constraint on every direction by interpolating on a dense pencil
(sec:directions). -/
theorem restore (S : Finset (V F)) (k : 13/1000*R ≤ #S)
    (h : ∀ s ∈ S, good f s) : Legal f := by
  intro d y
  obtain ⟨x,p⟩ := pencil S d q k
  let T := hits S d x
  have n : 1 < #T := lt_trans (by norm_num : 1 < 918) p
  have m (i) (hi : i ∈ T) := h (shift d x i) (mem_filter.mp hi).2
  obtain ⟨i,j,hi,hj,e⟩ := one_lt_card_iff.mp n
  let w (r t : F) := f (shift y (shift d x r) t)
  have a (t : F) : Degree 918 (fun r => w r t) := by
    have J := diff_path q f (m i hi) (m j hj) (y+t • d) (t*(j-i)⁻¹)
    have K : shift d x j - shift d x i = (j-i) • x := by
      rw [shift,shift,sub_smul]
      abel
    rw [K] at J
    simp only [mul_smul, inv_smul_smul₀ (sub_ne_zero.mpr e.symm)] at J
    simpa only [w,shift,smul_add,add_assoc,smul_comm t] using J
  let E : T ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  have z := Degree.propagate E w a (by rw [Fintype.card_coe]; exact p)
    (m:=459) (fun i => m i.val i.prop y) 0
  simpa only [w,shift,zero_smul,add_zero] using z

#print axioms restore
end MIPStar.GapFormal.ScalePrice.Wide
