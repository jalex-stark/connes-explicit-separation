import Connes.GapFormal.CurveCov
import Connes.GapFormal.LocalRecovery

/-! Dinur/paper/costprices.tex and costreuse.tex. Keep the unrestricted
slope, including zero. Conditional on any specified distinct slots the
two points have the uniform product law (sec:prices). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]

section

/-- Origin and direction vectors of an unrestricted affine batch. -/
abbrev Coord (F : Type) := Point F × Point F
variable (s : Fin 12 ↪ F)
/-- Evaluate the affine pair at a designated slot parameter. -/
def slot (b : Coord F) (i : Fin 12) := b.1 + s i • b.2
/-- Recover the point in a visible batch at one of its twelve slots. -/
def member (b : Batch F) (i : Fin 12) := slot s (b.1,b.2.1) i

/-- The difference of two slots is their scalar separation times the direction. -/
lemma slot_sub (b : Coord F) (i j : Fin 12) :
    slot s b i-slot s b j = (s i-s j) • b.2 := by
  rw [sub_smul]
  simp only [slot,add_sub_add_left_eq_sub]

/-- Two distinct slot values determine the affine pair. -/
lemma slot_inj {i j : Fin 12} (h : i ≠ j) :
    Function.Injective (fun b => (slot s b i,slot s b j)) := by
  intro a b hab
  obtain ⟨u,v⟩ := Prod.mk.inj hab
  have e := congrArg₂ (· - ·) u v
  dsimp only at e
  rw [slot_sub,slot_sub] at e
  have m : a.2 = b.2 := by
    have z := congrArg (fun t : Point F => (s i-s j)⁻¹ • t) e
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (s.injective.ne h))] using z
  unfold slot at u
  rw [m] at u
  exact Prod.ext (add_right_cancel u) m

variable [Fintype F]

/-- Any designated slot of a uniform affine pair is uniform. -/
theorem one (i : Fin 12) (g : Point F → ℝ) :
    (Draw.uniform (Coord F)).E (fun b => g (slot s b i)) = (Draw.uniform (Point F)).E g := by
  rw [uniform_prod,Draw.flip]
  exact (Draw.cong _ fun y => uniform_equiv (Equiv.addRight (s i • y)) g).trans (Draw.const ..)

/-- Any two distinct slots are jointly uniform. -/
theorem two {i j : Fin 12} (h : i ≠ j) (g : Coord F → ℝ) :
    (Draw.uniform (Coord F)).E (fun b => g (slot s b i,slot s b j)) =
      (Draw.uniform (Coord F)).E g := by
  exact uniform_equiv (Equiv.ofBijective (fun b => (slot s b i,slot s b j))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_inj s h,rfl⟩)) g

/-- Append an independent key to a uniform origin and direction. -/
def bunch (F : Type) [Field F] [Fintype F] (p : Draw BatchKey) : Draw (Batch F) :=
  ((Draw.uniform (Coord F)).product p).map (fun b => (b.1.1,b.1.2,b.2))

/-- Evaluate the keyed batch law by sampling the affine pair and key separately. -/
lemma bunch_E (p : Draw BatchKey) (f : Batch F → ℝ) :
    (bunch F p).E f = (Draw.uniform (Coord F)).E (fun b => p.E fun k => f (b.1,b.2,k)) := by
  simp only [bunch,Draw.map_E,Draw.product_E]

end

/-! Dinur/paper/costprices.tex. Exact variance reduction by the
number of slots using the diagonal and off-diagonal laws separately (sec:prices). -/
variable [Fintype F] (s : Fin 12 ↪ F) (p : Draw BatchKey)

section

/-- Average a point statistic over the twelve batch slots. -/
def sampled (f : Point F → ℝ) (b : Batch F) :=
  (Draw.uniform (Fin 12)).E (fun i => f (member s b i))

variable (f : Point F → ℝ)
/-- Each keyed batch slot has the uniform point marginal. -/
lemma member_E (i : Fin 12) :
    (bunch F p).E (fun b => f (member s b i)) = (Draw.uniform (Point F)).E f := by
  simp only [bunch_E,member,Draw.const,one]

/-- The batch average has the same mean as a uniform point. -/
lemma sampled_E : (bunch F p).E (sampled s f) = (Draw.uniform (Point F)).E f := by
  unfold sampled
  rw [Draw.flip]
  simp only [member_E,Draw.const]

/-- Distinct centered slots have zero cross term and identical slots give the variance. -/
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

/-- Write a squared mean as a mean over two independent samples. -/
lemma score_sq {I : Type} [Fintype I] (w : Draw I) (g : I → ℝ) :
    (w.E g)^2 = w.E fun i => w.E fun j => g i*g j := by
  simp only [Draw.scale,Draw.scale',sq]

/-- Averaging twelve pairwise independent slots divides the variance by twelve. -/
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

end

/-! The joint line and batch law and
its two marginals. The batch includes a visible independent key (sec:prices). -/
variable (c : Chart F) {X Y : Type} (e : Protocol X Y F)

/-- Sampling a slot and incident line gives the uniform line marginal. -/
lemma avg_line (f : Line F → ℝ) :
    (bunch F p).E (sampled s (atPoint c f)) = (Draw.uniform (Line F)).E f := by
  rw [sampled_E]
  have m := congrArg (fun w => Draw.E w f) (marginal c)
  dsimp only at m
  rw [Draw.bind_E] at m
  exact m

/-- Combine the slot variance reduction with contraction by the incident line law. -/
lemma var_line [CharP F 2] (q : Fintype.card F = 2^18) (f : Line F → ℝ) :
    Moving.variance (bunch F p) (sampled s (atPoint c f)) ≤
    W.sj^2*Moving.variance (Draw.uniform (Line F)) f := by
  rw [sampled_var,W.sj,Real.sq_sqrt (by norm_num [W.s₀])]
  linarith only [line_bound c q f]

/-- Rebalance reciprocal variance weights across a square-root contraction. -/
lemma transfer {u v a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    a/r*(r^2*u)+(a/r)⁻¹*v = r*(a*u+a⁻¹*v) := by
  field_simp

/-- The line and batch test has its prescribed marginals and mixed correlation bound. -/
theorem J [CharP F 2] (q : Fintype.card F = 2^18) (h : e.lines = through c)
    (hb : e.batches = bunch F p) (hs : e.atSlot = member s) :
    Moving.Coupled e.usual e.batches e.packed W.sj := by
  rw [Protocol.usual,h,marginal,Protocol.packed,h,hb,hs]
  constructor
  · intro f
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E]
    exact avg_line s p c f
  · intro g
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E,Draw.const]
  · intro f g a ha
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E,Draw.scale']
    have hp := div_pos ha W.sj_pos
    have k := young (bunch F p) (sampled s (atPoint c f)) g hp
    rw [avg_line] at k
    refine k.trans ?_
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (var_line s p c q f) hp.le) _).trans
      (le_of_eq (transfer ha W.sj_pos))

end MIPStar.GapFormal.ScalePrice.Curve
