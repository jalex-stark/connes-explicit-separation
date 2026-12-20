import Connes.Dinur.CutoffSecant

/-! The three scalar polynomial tests at exponent 74/5, for both geometries.
No off-line calculation is trusted for the polynomial coefficients. -/
namespace MIPStar.Connes.Dinur.CutoffSlope
open Set
noncomputable section
set_option maxHeartbeats 2600000

def Y (u : ℝ) := 1-1.977+1.977*u
def rise (u : ℝ) := Y u-1+0.122
def base : ℝ := 1.52 / 0.98
def f (u h c : ℝ) := 0.0181+0.274*(Y u)^2/2+0.726*(Y u)^3/3-c*h^2
def df (u h c : ℝ) := 1.977*(0.274*Y u+0.726*(Y u)^2-2*c*h)
def gap (u B h c : ℝ) := B*u^2-u*df u h c+(1-5/37)*f u h c

-- Bernstein expansions on each entire interval.

private theorem start {u : ℝ} (lo : 1/2 ≤ u) (hi : u ≤ 4/5) :
    0 ≤ gap u (price) (0) base := by
  have a : 0 ≤ u-(1/2) := sub_nonneg.mpr lo
  have b : 0 ≤ (4/5)-u := sub_nonneg.mpr hi
  have eq : gap u (price) (0) base =
      (47354134665601/3996000000000)*((4/5)-u)^3 +
      (71421755507789/1665000000000)*((4/5)-u)^2*(u-(1/2)) +
      (71330781172511/1665000000000)*((4/5)-u)*(u-(1/2))^2 +
      (121801504801633/15609375000000)*(u-(1/2))^3 := by
    simp only [gap,df,f,base,Y,price]
    ring
  rw [eq]
  positivity

private theorem toKnot {u : ℝ} (lo : 4/5 ≤ u) (hi : u ≤ 1-w) :
    0 ≤ gap u (height-rising*(1-w)+rising*u) (0) base := by
  have a : 0 ≤ u-(4/5) := sub_nonneg.mpr lo
  have b : 0 ≤ (1-w)-u := sub_nonneg.mpr hi
  have eq : gap u (height-rising*(1-w)+rising*u) (0) base =
      (37918300925794753673289/11814552616375000000000)*((1-w)-u)^3 +
      (99716994323917372114359/9451642093100000000000)*((1-w)-u)^2*(u-(4/5)) +
      (21008867819204622973/2554497863000000000)*((1-w)-u)*(u-(4/5))^2 +
      (41667314213230231323/94516420931000000000)*(u-(4/5))^3 := by
    simp only [gap,df,f,base,Y,w,height,rising]
    ring
  rw [eq]
  positivity

private theorem fromKnot {u : ℝ} (lo : 1-w ≤ u) (hi : u ≤ 1) :
    0 ≤ gap u (height+falling*(1-w)+(-falling)*u) (rise u) base := by
  have a : 0 ≤ u-(1-w) := sub_nonneg.mpr lo
  have b : 0 ≤ (1)-u := sub_nonneg.mpr hi
  have eq : gap u (height+falling*(1-w)+(-falling)*u) (rise u) base =
      (41667314213230231323/8398297000000000000)*((1)-u)^3 +
      (17210195065199765559863/58788079000000000000)*((1)-u)^2*(u-(1-w)) +
      (37628158897306024617/117576158000000000)*((1)-u)*(u-(1-w))^2 +
      (84953945426841/4199148500000)*(u-(1-w))^3 := by
    simp only [gap,df,f,base,rise,Y,w,height,falling]
    ring
  rw [eq]
  positivity

theorem aboveKnot {u c : ℝ} (lo : 1-w ≤ u) (hi : u ≤ 1) (hc : base ≤ c) :
    0 ≤ gap u (height+falling*(1-w)+(-falling)*u) (rise u) c := by
  have a := fromKnot lo hi
  have h : 0 ≤ rise u := by
    unfold w at lo
    unfold rise Y
    linarith only [lo]
  have h' : 0 ≤ 2*1.977*u-(1-5/37)*rise u := by
    unfold w at lo
    unfold rise Y
    linarith only [lo]
  have term := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg h h')
  unfold gap f df at a ⊢
  linarith only [term,a]

/-- Conditions on v = b' in the two smooth parts with positive Y.
The derivative identities are the integrating factor equation
and its derivative. No information below u=1/2 except nonnegativity
and continuity is necessary. -/
def AtPoint (v : ℝ → ℝ) (u h c : ℝ) : Prop :=
  ∃ b d : ℝ, 0 ≤ b ∧ HasDerivAt v d u ∧
    u*v u-5/37*b = f u h c ∧ u*d+(1-5/37)*v u = df u h c

private theorem ceilingAt {u h c B : ℝ} {v : ℝ → ℝ}
    (hp : 0 < u) (hv : AtPoint v u h c)
    (bound : 0 ≤ gap u B h c) :
    ∃ d, HasDerivAt v d u ∧ d ≤ B := by
  obtain ⟨b,d,hb,hd,e,a⟩ := hv
  refine ⟨d,hd,localBound hp (by norm_num) (by norm_num) hb e a ?_⟩
  unfold gap at bound
  linarith only [bound]

theorem penalty {v : ℝ → ℝ} {γ c : ℝ}
    (cont : ContinuousOn v (Icc 0 1)) (pos : ∀ z ∈ Icc 0 1, 0 ≤ v z)
    (gain : γ ≤ v 1) (small : γ ≤ 0.39) (hc : base ≤ c)
    (left : ∀ u ∈ Ioo (1/2) (1-w), AtPoint v u 0 c)
    (right : ∀ u ∈ Ioo (1-w) 1, AtPoint v u (rise u) c)
    {u : ℝ} (hu : u ∈ Icc 0 1) : γ-price*(1-u) ≤ v u := by
  have h : (4:ℝ)/5 < 1-w := by norm_num [w]
  refine secant cont pos gain small ?_ ?_ ?_ hu
  · intro y hy
    obtain ⟨a,b⟩ := hy
    apply ceilingAt (by linarith only [a]) (left y ⟨a,b.trans h⟩)
    simpa [gap,df,f] using start a.le b.le
  · intro y hy
    obtain ⟨a,b⟩ := hy
    apply ceilingAt (by linarith only [a]) (left y ⟨by linarith only [a],b⟩)
    simpa [gap,df,f] using toKnot a.le b.le
  · intro y hy
    exact ceilingAt (by linarith only [h,hy.1]) (right y hy) (aboveKnot hy.1.le hy.2.le hc)

theorem multipliers :
    base ≤ 16538775615242233101/10877325369165865324/0.98 ∧
    base ≤ 11408147520283425429/7436082106162846040/0.98 := by
  norm_num [base]

#print axioms aboveKnot
#print axioms penalty
#print axioms multipliers

end
end MIPStar.Connes.Dinur.CutoffSlope
