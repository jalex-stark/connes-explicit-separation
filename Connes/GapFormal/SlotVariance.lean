import Connes.GapFormal.AffineSlots

/-! Dinur/paper/costprices.tex. Exact variance reduction by the
number of slots using the diagonal and off-diagonal laws separately. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

variable [Fintype F] (s : Fin 12 ↪ F) (p : Draw BatchKey)


/-- Average a point statistic over the twelve batch slots (sec:prices). -/
def sampled (f : Point F → ℝ) (b : Batch F) :=
  (Draw.uniform (Fin 12)).E (fun i => f (member s b i))

variable (f : Point F → ℝ)
/-- Each keyed batch slot has the uniform point marginal (sec:prices). -/
lemma member_E (i : Fin 12) :
    (bunch F p).E (fun b => f (member s b i)) = (Draw.uniform (Point F)).E f := by
  simp only [bunch_E,member,Draw.const,one]

/-- The batch average has the same mean as a uniform point (sec:prices). -/
lemma sampled_E : (bunch F p).E (sampled s f) = (Draw.uniform (Point F)).E f := by
  unfold sampled
  rw [Draw.flip]
  simp only [member_E,Draw.const]

/-- Distinct centered slots have zero cross term and identical slots give the variance
(sec:prices). -/
lemma member_pair (i j : Fin 12) :
    (bunch F p).E (fun b => f (member s b i)*f (member s b j)) =
    ((Draw.uniform (Point F)).E f)^2 +
    if j = i then Moving.variance (Draw.uniform (Point F)) f else 0 := by
  split
  next e =>
    rw [e,Moving.variance,add_sub_cancel]
    simp only [pow_two]
    exact member_E s p (fun x => f x*f x) i
  next e =>
    simp only [bunch_E,member,Draw.const,add_zero]
    rw [two s (Ne.symm e) (fun z => f z.1*f z.2),uniform_prod]
    simp only [Draw.scale,Draw.scale',sq]

/-- Write a squared mean as a mean over two independent samples (sec:prices). -/
lemma score_sq {I : Type} [Fintype I] (w : Draw I) (g : I → ℝ) :
    (w.E g)^2 = w.E fun i => w.E fun j => g i*g j := by
  simp only [Draw.scale,Draw.scale',sq]

/-- Averaging twelve pairwise independent slots divides the variance by twelve (sec:prices). -/
theorem sampled_var :
    Moving.variance (bunch F p) (sampled s f) =
      (1/12)*Moving.variance (Draw.uniform (Point F)) f := by
  rw [Moving.variance,sampled_E]
  have h (b : Batch F) : (sampled s f b)^2 = (Draw.uniform (Fin 12)).E fun i =>
      (Draw.uniform (Fin 12)).E fun j => f (member s b i)*f (member s b j) :=
    score_sq _ (fun i => f (member s b i))
  simp_rw [h]
  rw [Draw.flip]
  simp_rw [(bunch F p).flip,member_pair,Draw.add,Draw.const]
  have hi (i : Fin 12) (r : ℝ) :
      (Draw.uniform (Fin 12)).E (fun j => if j = i then r else 0) = (1/12)*r := by
    simp [Draw.E,Draw.uniform]
  simp only [hi,Draw.const]
  ring

#print axioms member_E
#print axioms member_pair
#print axioms sampled_var
end MIPStar.GapFormal.ScalePrice.Curve
