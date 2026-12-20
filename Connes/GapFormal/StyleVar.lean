import Connes.GapFormal.Styles

/-! Dinur/paper/costrest.tex. Exact second moment of the role tilt before
forgetting the hidden role, then the bound for the actual sampler. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]
namespace Menu.Typed
variable {m : Menu X} {s : X → Style} (h : m.Typed s) (v : m.Valid) (q : ℝ)
include h

omit h in
/-- Evaluate the second moment of the average of two independent draws (sec:inspect). -/
private lemma mean_square (p : Draw X) (f : X → ℝ) :
    (p.product p).E (fun z => ((f z.1 + f z.2)/2)^2) =
      (p.E (fun x => f x ^ 2) + p.E f ^ 2)/2 := by
  have e (x y : ℝ) : ((x+y)/2)^2 = (1/4)*(x^2 + 2*x*y + y^2) := by ring
  simp only [Draw.product_E,e,Draw.scale,Draw.add,Draw.const,Draw.scale',sq]
  ring

/-- The second moment for two independent prompts reduces to the style moment (sec:inspect). -/
lemma independent_second : m.independent.E (fun z => W.mid q (s z.1) (s z.2)^2) =
    W.moment q := by
  rw [independent]
  have e := mean_square m.ν (fun x => W.d q (s x))
  rw [nu_E,nu_E] at e
  simp only [h.const _ (W.d q),h.const _ (fun i => W.d q i ^ 2)] at e
  exact e

include v
/-- Evaluate the second moment before averaging out the hidden roles (sec:inspect). -/
lemma exact_second :
    m.integrate (q^2) (fun z => W.mid q (s z.1) (s z.2)^2) = W.second q := by
  have hm : Marginals (fair m.B) (m.side .full) (m.side .full) :=
    ⟨v.b,fun f => (fair_swap m.B (fun z => f z.1)).trans (v.b f)⟩
  rw [expand,h.joint_mid v.p,h.joint_mid v.j,h.joint_mid v.a,h.joint_mid v.c,
    h.joint hm (fun i j => W.mid q i j^2),h.joint_mid v.i,h.independent_second]
  unfold W.second
  ring

variable (V : X → X → D → D → Bool)

/-- The covariance budget is for this exact prompt pair (sec:inspect). -/
theorem centered [Fintype D] (hq : 0 < q) :
    avg (m.physical V) (fun x y => (1-m.tilt s q x y)^2) ≤ W.second q - 1 := by
  let G := m.physical V
  have hn : G.total ≠ 0 := by unfold G physical; rw [m.total,W.total]; norm_num
  have he := m.average_sq V s q
  rw [h.exact_second v q] at he
  have hm := h.mean v hq V
  have ec := center_sq G hn (m.tilt s q)
  rw [hm,one_pow] at ec
  simp_rw [show ∀ u : ℝ, (1-u)^2 = (u-1)^2 by intro u; ring]
  exact ec.trans_le (sub_le_sub he le_rfl)

/-- The exact rate constants from SecantRun suffice for the visible tilt (sec:inspect). -/
theorem row [Fintype D] (i : Fin 3) :
    avg (m.physical V) (fun x y => (1-m.tilt s (SecantRun.cuts i).q x y)^2) ≤
      (SecantRun.rates i).var :=
  (h.centered v _ V (rowSigns i).1).trans (W.row_variance i)

#print axioms independent_second
#print axioms exact_second
#print axioms row
end Menu.Typed
end MIPStar.GapFormal.ScalePrice
