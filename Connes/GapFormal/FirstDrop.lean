import Connes.GapFormal.FirstStage

/-! costtranscript.tex prop:correction. A functional witness for the last high degree. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)

local notation "Pts" => (Draw.uniform (Wide.V F))

omit [CharP F 2] [Algebra (ZMod 2) F]
variable (q : Fintype.card F = 2^18)
include q

/-- A nonzero value and degree at most 2,295 along its lines bound the zero fraction by 0.009
(prop:correction). -/
theorem find_rare (u : Wide.V F) (f : Wide.V F → F)
    (h : ∀ d, Degree 2295 (fun t => f (Wide.shift u d t))) (k : f u ≠ 0) :
    (Pts).E (fun z => if f z = 0 then 1 else 0) ≤ 9/1000 := by
  let g (z) : ℝ := if f z = 0 then 1 else 0
  have j (d : F) : (Pts).E (fun x => g (Wide.shift u x d)) =
      (Pts).E g - (if 0 = d then (Pts).E g else 0) := by
    by_cases a : d = 0
    · simp only [a,Wide.shift,zero_smul,add_zero,g,if_neg k,Draw.const,if_true,sub_self]
    rw [if_neg (Ne.symm a),sub_zero]
    exact uniform_equiv (Wide.turn u a) g
  have z := (Pts).mono fun d => zero_bound q (h d)
    (show f (Wide.shift u d 0) ≠ 0 by simpa [Wide.shift] using k)
  change (Pts).E (fun d => (Par).E (fun t => g (Wide.shift u d t))) ≤ _ at z
  rw [Draw.flip] at z
  simp only [j,Draw.sub,Draw.const,Wide.diagonal q] at z
  change (Pts).E g ≤ _
  norm_num at z
  linarith only [z]

omit q [Fintype F] in
/-- Characterize degree at most 68 by interpolation at 69 distinct values (prop:correction). -/
lemma interp_iff (i : Fin 69 ↪ F) (f : F → F) :
    Degree 68 f ↔ ∀ x, f x = ∑ j, f (i j)*Degree.coeffAt i x j := by
  refine ⟨fun h => Degree.interp i h (by rw [Fintype.card_fin]; decide),fun h => ?_⟩
  rw [show f = fun x => ∑ j, f (i j)*Degree.coeffAt i x j from funext h]
  refine Degree.sum (v:=fun j x => f (i j)*Degree.coeffAt i x j) fun j => scale _ ?_
  have k := Degree.coeff_degree i j
  rw [Fintype.card_fin] at k
  exact k

variable (f : Wide.V F → F → F)
/-- A high-degree slice rarely becomes low degree under a random specialization
(prop:correction). -/
theorem rare_drop (h : ∀ x u t, Degree 2295 (fun y : F => f (Wide.shift x u y) t))
    (k : ∃ x, ¬Degree 68 (f x)) :
    (Pts).E (fun x => if Degree 68 (f x) then 1 else 0) ≤ 9/1000 := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 69) ≤ Fintype.card F by rw [q,Fintype.card_fin]; norm_num)
  obtain ⟨x,a⟩ := k
  rw [interp_iff i] at a
  push_neg at a
  obtain ⟨t,p⟩ := a
  let b (x : Wide.V F) := f x t-∑ j, f x (i j)*Degree.coeffAt i t j
  have m (u : Wide.V F) : Degree 2295 (fun y : F => b (Wide.shift x u y)) := by
    simp only [b,show ∀ x y : F, x-y=x+(-1)*y by intro x y; ring]
    exact (h x u t).add (scale _ (Degree.sum
      (v:=fun j y => f (Wide.shift x u y) (i j)*Degree.coeffAt i t j)
      (fun j => (h x u _).mul (Degree.const 0 _))))
  refine le_trans ((Pts).mono ?_) (find_rare q x b m (sub_ne_zero.mpr p))
  intro y
  by_cases l : Degree 68 (f y)
  · rw [if_pos l,if_pos (sub_eq_zero.mpr ((interp_iff i _).mp l t) : b y = 0)]
  rw [if_neg l]
  split <;> norm_num

#print axioms rare_drop
end MIPStar.GapFormal.ScalePrice.First
