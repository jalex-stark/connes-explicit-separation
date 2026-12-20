import Connes.GapFormal.FirstDrop

/-! costtranscript.tex prop:correction. Degree control after prefix specialization. -/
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

namespace Stage
local notation "Pts" => (Draw.uniform (Wide.V F))
variable (E : Fin 4 ↪ F) (j : Fin 153)

omit [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] in
/-- An affine change of prefix gives an affine change of the filled vector (prop:correction). -/
lemma affine_replace (u v : Wide.V F) (s : Rest j.succ) (t a : F) :
    replace E j (past j (Wide.shift u v a)) s t =
    Wide.shift (replace E j (past j u) s t) (previous j (past j v)) a := by
  funext i
  by_cases k : i = j
  · subst i
    simp [Wide.shift,replace,previous]
  simp only [Wide.shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,replace,Function.update_of_ne k]
  by_cases e : i.val < j.val
  · have h : ¬j.val+1 ≤ i.val := by omega
    simp only [fill,Fin.val_succ,dif_neg h,previous,dif_pos e,past,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
  have h : j.val+1 ≤ i.val := by omega
  simp only [fill,Fin.val_succ,dif_pos h,previous,dif_neg e,mul_zero,add_zero]

variable (r : Root F) (e : Frame F)
variable (c : Check) (d : Bool) (p : Pair F)

variable (w : Weight F) (l : Wide.Outcome F)

/-- True partial sums of the decoded payload at all nodes (prop:correction). -/
def truth (z : Wide.V F) := claims r.sym (polyH r e c d p w l) z
/-- Partial polynomial of the decoded payload at a specified stage (prop:correction). -/
def slice (j : Fin 153) (z : Wide.V F) :=
  partialAt r.sym j (polyH r e c d p w l) (past j z)

/-- The partial polynomial has degree at most 1839 (prop:correction). -/
lemma degree (z : Wide.V F) : Degree 1839 (slice r e c d p w l j z) :=
  Degree.sum (v:=fun v t => polyH r e c d p w l (replace r.sym j (past j z) v t))
    (fun v => axis r e c d p w l j (fill r.sym j.succ (previous j (past j z)) v))

/-- Varying the earlier challenges gives degree at most 2295 along lines (prop:correction). -/
lemma prev_degree (u v : Wide.V F) (t : F) :
    Degree 2295 (fun a : F => slice r e c d p w l j (Wide.shift u v a) t) := by
  simp only [slice,partialAt,affine_replace]
  exact Degree.sum (v:=fun s a => polyH r e c d p w l
    (Wide.shift (replace r.sym j (past j u) s t) (previous j (past j v)) a))
    (fun _ => line r e c d p w l _ _)

/-- A stage with excess degree rarely loses it at a random prefix (prop:correction). -/
theorem hidden (q : Fintype.card F = 2^18)
    (h : ∃ z, ¬Degree 68 (slice r e c d p w l j z)) :
    (Pts).E (fun z => if Degree 68 (slice r e c d p w l j z) then 1 else 0) ≤ 9/1000 :=
  rare_drop q _ (prev_degree j r e c d p w l) h

#print axioms degree
#print axioms hidden
end Stage
end MIPStar.GapFormal.ScalePrice.First
