import Connes.GapFormal.MenuHidden

/-! Dinur/paper/costrest.tex. Transport format-specific expectations
under the remaining law back to the independent one-prompt marginal. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]
open scoped Classical
namespace Menu
variable (m : Menu X) (s : X → Style)

/-- On the support of a conditional draw the corresponding format is known (sec:inspect). -/
def Typed : Prop := ∀ i x, (m.side i).w x ≠ 0 → s x = i

variable {m s} {q : ℝ}

/-- Factor a style-dependent multiplier out of an expectation on that style (sec:inspect). -/
lemma Typed.apply (h : m.Typed s) (i : Style) (f : Style → ℝ) (v : X → ℝ) :
    (m.side i).E (fun x => f (s x)*v x) = f i*(m.side i).E v := by
  rw [← Draw.scale]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : (m.side i).w x = 0
  · simp [hx]
  · simp [h i x hx]

/-- A style observable is constant on its designated prompt law (sec:inspect). -/
lemma Typed.const (h : m.Typed s) (i : Style) (f : Style → ℝ) :
    (m.side i).E (fun x => f (s x)) = f i := by
  simpa only [mul_one,Draw.const] using h.apply i f (fun _ => 1)

/-- Change of marginal on either side. The tilt is the derivative for the unnormalized skip law,
so no normalization factor appears here (sec:inspect). -/
theorem Typed.transport (h : m.Typed s) (hq : 0 < q) (v : X → ℝ) :
    let f := fun x => W.d q (s x)*v x
    W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f = m.ν.E v := by
  simp only [h.apply,← mul_assoc,W.apply_density hq,nu_E,W.ν,zero_mul,add_zero]

/-- Transport the left tilted marginal to the independent prompt law (sec:inspect). -/
theorem Typed.left (h : m.Typed s) (v : m.Valid) (hq : 0 < q) (f : X → ℝ) :
    m.integrate q (fun z => W.d q (s z.1)*f z.1) = m.ν.E f :=
  (m.left v q (fun x => W.d q (s x)*f x)).trans (h.transport hq f)

/-- Transport the right tilted marginal to the independent prompt law (sec:inspect). -/
theorem Typed.right (h : m.Typed s) (v : m.Valid) (hq : 0 < q) (f : X → ℝ) :
    m.integrate q (fun z => W.d q (s z.2)*f z.2) = m.ν.E f :=
  (m.right v q (fun x => W.d q (s x)*f x)).trans (h.transport hq f)

/-- The observable tilt has unit mean under physical play (sec:inspect). -/
theorem Typed.mean (h : m.Typed s) (v : m.Valid) (hq : 0 < q) (V : X → X → D → D → Bool) :
    avg (m.physical V) (m.tilt s q) = 1 := by
  have he := m.average_tilt V s q (fun _ _ => 1)
  have hl := h.left v hq (fun _ => 1)
  have hr := h.right v hq (fun _ => 1)
  simp only [mul_one,Draw.const] at he hl hr
  rw [he]
  unfold integrate W.mid
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
  unfold integrate at hl hr
  rw [hl,hr]
  norm_num

/-- A positive-mass sample from a style distribution has that style (sec:inspect). -/
private lemma from_one {Y : Type} [Fintype Y] {p : Draw Y} {g : Y → X} {i : Style}
    (h : m.Typed s) (w : ∀ f, p.E (fun z => f (g z)) = (m.side i).E f)
    (z : Y) (hz : p.w z ≠ 0) : s (g z) = i := by
  apply h i
  intro he
  have key := w (fun x => if x = g z then 1 else 0)
  have e : 0 < p.E (fun y => if g y = g z then 1 else 0) := by
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f:=fun y => p.w y*(if g y = g z then 1 else 0)) ?_ (mem_univ z))
    · simpa using lt_of_le_of_ne (p.pos z) (Ne.symm hz)
    · intro y _
      dsimp only
      split <;> simp [p.pos]
  exact (lt_irrefl (0:ℝ)) (e.trans_eq (key.trans (by simp [Draw.E,he])))

/-- Evaluate a style-pair observable on a draw with the specified marginals (sec:inspect). -/
lemma Typed.joint (h : m.Typed s) {p : Draw (X × X)} {i j : Style}
    (marg : Marginals p (m.side i) (m.side j)) (f : Style → Style → ℝ) :
    p.E (fun z => f (s z.1) (s z.2)) = f i j := by
  rw [← p.const (f i j)]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : p.w z = 0
  · simp [he]
  · simp [from_one (g:=Prod.fst) h marg.left z he,from_one (g:=Prod.snd) h marg.right z he]

/-- The squared symmetric density is unchanged by fair orientation (sec:inspect). -/
lemma Typed.joint_mid (h : m.Typed s) {p : Draw (X × X)} {i j : Style}
    (marg : Marginals p (m.side i) (m.side j)) (q : ℝ) :
    (fair p).E (fun z => W.mid q (s z.1) (s z.2) ^ 2) = W.mid q i j ^ 2 := by
  rw [fair_E,h.joint marg (fun i j => W.mid q i j ^ 2)]
  have e := h.joint marg (fun i j => W.mid q j i ^ 2)
  dsimp only [Prod.fst_swap,Prod.snd_swap]
  rw [e]
  unfold W.mid
  ring

#print axioms Typed.transport
#print axioms Typed.mean
#print axioms Typed.joint_mid
end Menu
end MIPStar.GapFormal.ScalePrice
