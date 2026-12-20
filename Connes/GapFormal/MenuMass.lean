import Connes.GapFormal.Menu

/-! Dinur/paper/costrest.tex eq:inspect and costscaleprice.tex. Integrate
out all roles and define the actual question-pair game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]
namespace Menu
variable (m : Menu X)

/-- Visible weight contributed by the five active roles (eq:inspect). -/
def act (z : X × X) :=
  W.P*(fair m.P).w z + W.J*(fair m.J).w z + W.A*(fair m.A).w z +
    W.C*(fair m.C).w z + W.B*(fair m.B).w z

/-- Visible weight of the pilot and independent draws (eq:inspect). -/
def idle (z : X × X) := W.I*(fair m.I).w z + W.ind*m.independent.w z

/-- Visible pair weight after discounting the active roles (eq:inspect). -/
def raw (q : ℝ) (z : X × X) := q*m.act z + m.idle z

/-- Unnormalized expectation under the discounted law (eq:inspect). -/
def integrate (q : ℝ) (f : X × X → ℝ) := ∑ z, m.raw q z * f z

/-- Active pair weights are nonnegative (eq:inspect). -/
lemma act_nn (z) : 0 ≤ m.act z := by
  obtain ⟨p,j,_,a,c,b,_⟩ := W.positive
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg p.le ((fair _).pos _))
    (mul_nonneg j.le ((fair _).pos _))) (mul_nonneg a.le ((fair _).pos _)))
    (mul_nonneg c.le ((fair _).pos _))) (mul_nonneg b.le ((fair _).pos _))

/-- Idle pair weights are nonnegative (eq:inspect). -/
lemma idle_nn (z) : 0 ≤ m.idle z := by
  obtain ⟨_,_,i,_,_,_,_,_,_,h,_⟩ := W.positive
  exact add_nonneg (mul_nonneg i.le ((fair _).pos _)) (mul_nonneg h.le (m.independent.pos _))

/-- A nonnegative active multiplier gives nonnegative visible weights (eq:inspect). -/
lemma raw_nn {q : ℝ} (hq : 0 ≤ q) (z) : 0 ≤ m.raw q z :=
  add_nonneg (mul_nonneg hq (m.act_nn _)) (m.idle_nn _)

/-- Separate all oriented role expectations from the independent part (eq:inspect). -/
theorem expand (q : ℝ) (f : X × X → ℝ) :
    m.integrate q f =
      q*(W.P*(fair m.P).E f + W.J*(fair m.J).E f + W.A*(fair m.A).E f +
        W.C*(fair m.C).E f + W.B*(fair m.B).E f) +
      (W.I*(fair m.I).E f + W.ind*m.independent.E f) := by
  simp only [integrate,raw,act,idle,Draw.E,add_mul,mul_add,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- Summing the visible weights gives the prescribed normalization (eq:inspect). -/
theorem normal (q : ℝ) : ∑ z, m.raw q z = W.U q := by
  simpa only [integrate,mul_one,Draw.const,W.U,W.work,add_assoc] using m.expand q (fun _ => 1)

/-- Exchanging players leaves the integrated observable unchanged (eq:inspect). -/
lemma reverse (q : ℝ) (f : X × X → ℝ) :
    m.integrate q (fun z => f z.swap) = m.integrate q f := by
  simp only [expand,fair_swap,ind_swap]

/-- Compute the first marginal as a weighted sum over styles (eq:inspect). -/
lemma left (h : m.Valid) (q : ℝ) (f : X → ℝ) :
    m.integrate q (fun z => f z.1) =
      W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f := by
  have e : W.ind*m.ν.E f = W.L*(m.side .line).E f +
      W.R*(m.side .batch).E f + W.F*(m.side .full).E f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hn,_⟩ := W.positive
    rw [nu_E,W.ν,W.ν,W.ν,mul_add,mul_add,← mul_assoc,← mul_assoc W.ind (W.R/W.ind),
      ← mul_assoc W.ind (W.F/W.ind),mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne',
      mul_div_cancel₀ _ hn.ne']
  rw [expand,h.p.fair_left,h.j.fair_left,h.a.fair_left,h.c.fair_left,h.b,h.i.fair_left,
    ind_left,e]
  simp only [W.h]
  ring

/-- Compute the second marginal using symmetry of the orientation (eq:inspect). -/
lemma right (h : m.Valid) (q : ℝ) (f : X → ℝ) :
    m.integrate q (fun z => f z.2) =
      W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f :=
  (m.reverse q (fun z => f z.1)).trans (m.left h q f)

/-- Game with no role tags. The physical law uses q = 1 (eq:inspect). -/
def game (V : X → X → D → D → Bool) (q : ℝ) (hq : 0 ≤ q) : Game X X D D where
  w x y := m.raw q (x,y)
  w_nonneg _ _ := m.raw_nn hq _
  V := V

variable (V : X → X → D → D → Bool) (q : ℝ) (hq : 0 ≤ q)

/-- The game total is the remaining slot mass (eq:inspect). -/
theorem total : (m.game V q hq).total = W.U q := by
  simpa only [Game.total,game,Fintype.sum_prod_type] using m.normal q

/-- Normalize the visible pair weights to obtain the game law (eq:inspect). -/
theorem pair : ∀ x y, (m.game V q hq).μ x y = m.raw q (x,y) / W.U q := by
  intro x y
  rw [Game.μ,m.total]
  rfl

/-- Divide an integrated payoff by the slot mass to obtain its game expectation (eq:inspect). -/
theorem avg_game (f : X → X → ℝ) :
    avg (m.game V q hq) f = m.integrate q (fun z => f z.1 z.2) / W.U q := by
  simp only [avg,m.pair,integrate,Fintype.sum_prod_type,div_mul_eq_mul_div,sum_div]

#print axioms expand
#print axioms left
#print axioms total
#print axioms avg_game
end Menu
end MIPStar.GapFormal.ScalePrice
