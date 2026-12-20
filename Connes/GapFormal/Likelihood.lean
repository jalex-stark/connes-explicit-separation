import Connes.GapFormal.AllEstimates
import Connes.GapFormal.BeamTails
import Connes.GapFormal.LumenTails

/-! Dinur/paper/costproduct.tex, eq:support. The likelihood ratio of an
independent prompt depends only on the format, type and prefix stage. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur Connes.Dinur.Transfer
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Tariff
variable (t : Tariff)

/-- Change from the mixture marginal to the independently sampled marginal (eq:support). -/
def density (i : Kind) := t.nu i / t.marginal i

/-- The four scalar coefficients are checked against the exact test weights and address gap. The
variance is evaluated under the actual mixture (eq:support). -/
structure Prices (r : Rates) (g : ℝ) : Prop where
  mean : ∑ i, t.marginal i * t.density i = 1
  variance : ∑ i, t.marginal i * (1-t.density i)^2 ≤ r.var
  gap : r.gap = t.rho * g / (t.total/100000000)
  variation : t.rho * (628/1000) * t.variation / t.total ≤ r.b2 * (1-t.rho)
  residual : (628/1000) * r.gap ≤ r.extra * (1-t.rho)

/-- Evaluate the mean density using zero contribution from prefix prompts (eq:support). -/
lemma mean : (∑ i, t.marginal i * t.density i) = t.evaluate t.density (fun _ => 0) := by
  apply t.evaluate_eq
  intro x
  simp [density,nu]

/-- Compute the squared deviation from one including all nineteen prefix stages (eq:support). -/
lemma variance : (∑ i, t.marginal i * (1-t.density i)^2) =
    t.evaluate (fun i => (1-t.density i)^2) (fun _ => 19) := by
  apply t.evaluate_eq
  intro x
  simp [density,nu]

/-- Beam, costterminal.tex, the nine count inequalities (eq:support). -/
theorem beam_prices : beamRates.Prices BeamRun.rates (95762/100000) := by
  constructor
  · rw [mean]
    norm_num [Matrix.cons_val_two,evaluate,density,marginal,rho,mu,nu,total,
      Measured.total,variation,beamRates]
  · rw [variance]
    norm_num [Matrix.cons_val_two,evaluate,density,marginal,rho,mu,nu,total,
      Measured.total,variation,beamRates,BeamRun.rates]
  · norm_num [BeamRun.rates,rho,total,Measured.total,beamRates]
  · norm_num [BeamRun.rates,rho,total,Measured.total,variation,beamRates]
  · norm_num [BeamRun.rates,rho,beamRates]

/-- Lumen, Signal/LUMEN.md, the ten count inequalities (eq:support). -/
theorem lumen_prices : lumenRates.Prices Lumen.rates (973255/1000000) := by
  constructor
  · rw [mean]
    norm_num [Matrix.cons_val_two,evaluate,density,marginal,rho,mu,nu,total,
      Measured.total,variation,lumenRates]
  · rw [variance]
    norm_num [Matrix.cons_val_two,evaluate,density,marginal,rho,mu,nu,total,
      Measured.total,variation,lumenRates,Lumen.rates]
  · norm_num [Lumen.rates,rho,total,Measured.total,lumenRates]
  · norm_num [Lumen.rates,rho,total,Measured.total,variation,lumenRates]
  · norm_num [Lumen.rates,rho,lumenRates]

variable {X Y A B : Type} [Fintype X] [Fintype Y] (G : Game X Y A B)

/-- A single common format law for either player (eq:support). -/
def HasLaw (f : X × Y → Kind) :=
  push (fun z : X × Y => G.μ z.1 z.2) f = t.marginal

/-- Pull back the marginal law of a format to the underlying questions (eq:support). -/
lemma HasLaw.avg_eq {t : Tariff} {G : Game X Y A B} {f : X × Y → Kind}
    (h : t.HasLaw G f) (p : Kind → ℝ) :
    avg G (fun x y => p (f (x,y))) = ∑ i, t.marginal i * p i := by
  unfold HasLaw at h
  rw [← h, push_expect, Fintype.sum_prod_type]
  rfl

/-- Average the likelihood ratios of both endpoint formats (eq:support). -/
def tilt (x : X → Kind) (y : Y → Kind) (i : X) (j : Y) :=
  (1/2:ℝ)*t.density (x i) + (1/2)*t.density (y j)

variable [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
/-- The symmetric likelihood ratio has unit mean (eq:support). -/
lemma tilt_mean {r : Rates} {g : ℝ} (h : t.Prices r g) (x : X → Kind) (y : Y → Kind)
    (hx : t.HasLaw G (fun z => x z.1)) (hy : t.HasLaw G (fun z => y z.2)) :
    avg G (t.tilt x y) = 1 := by
  have u := hx.avg_eq t.density
  have v := hy.avg_eq t.density
  simp only at u v
  unfold tilt
  rw [avg_add,avg_scale,avg_scale,u,v,h.mean]
  norm_num

/-- Bound the mean square tilt by the common marginal variance allowance (eq:support). -/
lemma tilt_var {r : Rates} {g : ℝ} (h : t.Prices r g) (x : X → Kind) (y : Y → Kind)
    (hx : t.HasLaw G (fun z => x z.1)) (hy : t.HasLaw G (fun z => y z.2)) :
    avg G (fun i j => (1-t.tilt x y i j)^2) ≤ r.var := by
  have u := hx.avg_eq (fun k => (1-t.density k)^2)
  have v := hy.avg_eq (fun k => (1-t.density k)^2)
  simp only at u v
  have hh : avg G (fun i j => (1-t.tilt x y i j)^2) ≤
      avg G (fun i j => (1/2)*(1-t.density (x i))^2 + (1/2)*(1-t.density (y j))^2) := by
    apply avg_mono
    intro i j
    unfold tilt
    linarith only [sq_nonneg (t.density (x i) - t.density (y j))]
  rw [avg_add,avg_scale,avg_scale,u,v] at hh
  linarith only [hh,h.variance]

#print axioms beam_prices
#print axioms lumen_prices
#print axioms tilt_mean
#print axioms tilt_var
end Tariff
end MIPStar.GapFormal.Signal
