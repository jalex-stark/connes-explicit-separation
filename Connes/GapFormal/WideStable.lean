import Connes.GapFormal.WideStart

/-! costdirections.tex. Stop at a minimum over a finite set of pairs. -/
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
open Correction (avg_eq exists_le_avg avg_univ avg_zero trim trim_size
  trim_mean trim_sub trim_le real_size ordered)
local notation "R" => (Fintype.card (V F) : ℝ)
open Correction (reserve reserve_start reserve_next)

/-- Keep K fixed at the starting size while trimming and correcting (sec:directions). -/
structure Stable (f : FunctionOn F) (K : ℝ) (g : FunctionOn F) (S : Finset (V F)) : Prop where
  initial : 4/100*R ≤ K
  bound : (#S:ℝ) ≤ K
  kept : reserve K (error g S) ≤ (#S:ℝ)
  moved : distance f g + 6*error g S ≤ 1/2

variable {f g : FunctionOn F} {K : ℝ} {S : Finset (V F)}

/-- The stable subset retains the required positive density (sec:directions). -/
lemma Stable.count (h : Stable f K g S) : 13/1000*R ≤ #S := by
  exact (reserved h.initial (error_nn g S)).trans h.kept

/-- Every stable direction set is nonempty (sec:directions). -/
lemma Stable.nonempty (h : Stable f K g S) : S.Nonempty := by
  exact dense (by norm_num) h.count

/-- The new reserve fits in the subset after trimming (sec:directions). -/
lemma Stable.trimmed (h : Stable f K g S) :
    reserve K (2/5*error g S) ≤ (#(trim S (err g) (1/10)):ℝ) :=
  reserve_next h.kept h.bound (error_nn _ _) (trim_size h.nonempty (err_nn g))

/-- Initialize the stable approximation with the first correction (sec:directions). -/
lemma Stable.start (q : Fintype.card F = 2^18) (h : (Pts).E (err f) < 172/1000) :
    ∃ (K : ℝ) (g : FunctionOn F) (S : Finset (V F)), Stable f K g S := by
  obtain ⟨T,s,n,i,k⟩ := first_move f q h
  refine ⟨#T,improve f s,T,n,le_rfl,reserve_start (by positivity) k,?_⟩
  change err f s + 6*error (improve f s) T ≤ 1/2
  unfold Two.cutoff at i
  linarith only [i,k]

/-- Reduce remaining error by a factor of two fifths preserving stability (sec:directions). -/
theorem Stable.update (q : Fintype.card F = 2^18) (h : Stable f K g S) :
    ∃ (u : FunctionOn F) (T : Finset (V F)), Stable f K u T ∧
      error u T ≤ 2/5*error g S := by
  let T := trim S (err g) (1/10)
  have c : 13/1000*R ≤ (#T:ℝ) := (reserved h.initial (mul_nonneg (by norm_num)
    (error_nn _ _))).trans h.trimmed
  have n := dense (by norm_num) c
  have i : error g T ≤ error g S := trim_mean n
  have p : 0 ≤ Two.cutoff-1/10 := by norm_num [Two.cutoff]
  have m := contract g T q (by norm_num) c p (fun j hj => by
    rw [sub_sub_cancel]; exact trim_le hj)
  have b : after g T ≤ 1/30*error g T := by
    unfold Two.cutoff at m
    linarith only [m,sq_nonneg (error g T),after_nn g T]
  obtain ⟨s,_,w⟩ := choose_next g T n
  have r : error (improve g s) T ≤ 2/5*error g S := by
    linarith only [err_nn g s,w,b,i,error_nn g T]
  refine ⟨improve g s,T,⟨h.initial,?_,?_,?_⟩,r⟩
  · have z : #T ≤ #S := card_le_card trim_sub
    exact le_trans (by exact_mod_cast z : (#T:ℝ) ≤ #S) h.bound
  · refine le_trans ?_ h.trimmed
    apply mul_le_mul_of_nonneg_left _ (by exact le_trans (by positivity) h.initial)
    linarith only [r]
  · linarith only [moving f g s,h.moved,w,b,i,error_nn g T,error_nn (improve g s) T]

variable (f : FunctionOn F)

/-- A stable approximation of minimum error has zero error on the selected directions
(sec:directions). -/
theorem minimum (q : Fintype.card F = 2^18) (h : (Pts).E (err f) < 172/1000) :
    ∃ (g : FunctionOn F) (S : Finset (V F)),
      13/1000*R ≤ #S ∧ distance f g ≤ 1/2 ∧ error g S = 0 := by
  obtain ⟨K,g,S,z⟩ := Stable.start q h
  let U := univ.filter fun a : FunctionOn F × Finset (V F) => Stable f K a.1 a.2
  have p : U.Nonempty := ⟨(g,S),mem_filter.mpr ⟨mem_univ _,z⟩⟩
  obtain ⟨⟨u,T⟩,i,j⟩ := exists_min_image U (fun a => error a.1 a.2) p
  have k : Stable f K u T := (mem_filter.mp i).2
  obtain ⟨v,B,w,t⟩ := Stable.update q k
  have y : error u T ≤ error v B := j (v,B) (mem_filter.mpr ⟨mem_univ _,w⟩)
  exact ⟨u,T,k.count,by linarith only [k.moved,error_nn u T],
    by linarith only [error_nn u T,y,t]⟩

#print axioms minimum
end MIPStar.GapFormal.ScalePrice.Wide
