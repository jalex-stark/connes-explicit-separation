import Connes.GapFormal.WideRestore

/-! costdirections.tex. Raw line correction below mean error .172. -/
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

/-- Zero correction error fixes the function in the specified direction (sec:directions). -/
lemma unchanged {f : FunctionOn F} {s : V F} (h : err f s = 0) : f = improve f s := by
  have i := avg_zero univ_nonempty (lossAt f s) (fun x => miss_nn _ _)
    ((avg_univ _).trans h)
  funext x
  have j := i x (mem_univ _)
  by_contra e
  simp [lossAt,Grove.Decode.miss,e] at j

/-- Mean raw line error below 0.172 gives a legal label at relative distance at most one half
(sec:directions). -/
theorem correct (q : Fintype.card F = 2^18) (f : FunctionOn F)
    (h : (Pts).E (err f) < 172/1000) :
    ∃ g : Label F, distance f g.val ≤ 1/2 := by
  obtain ⟨g,S,k,t,p⟩ := minimum f q h
  have e := avg_zero (S:=S) (dense (by norm_num) k) (err g) (err_nn g) p
  refine ⟨⟨g,restore q g S k ?_⟩,t⟩
  intro s hs x
  have z := improve_degree g x s
  rw [← unchanged (e s hs)] at z
  exact z

#print axioms correct
end MIPStar.GapFormal.ScalePrice.Wide
