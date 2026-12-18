module

public import Connes.RatioMatch.Scale
public import Connes.RaceMatch.Weighted

@[expose] public section
/-! Unscaled matching estimates and their change of normalization.
The model construction uses the short quadratic form as in HighClip. -/
namespace MIPStar.Connes.RaceMatch

open QuickMatch (Control)
open Matrix ThomGame.Analysis Crown Terminal Finset
open RatioMatch (window ratio budget price_le times cancel pos sq_ratio)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

structure Data (r : Plan) (g : ℝ) : Prop where
  time : Works r.w g
  root : 0 ≤ r.w.root
  mixed : 0 ≤ r.w.mixed
  approximation : 8*r.w.steps*r.w.root^2 + 64*budget r.w ≤ r.w.mixed^2
  distance : r.w.buffer + r.w.mixed ≤ r.p.error
  energy : 96*budget r.w ≤ r.p.error^2
  edit : r.o^2 + 4*r.b ≤ 2*r.w.root^2
  factor : r.p.factor = 256
  gamma : 0 < r.γ
  ep : 0 ≤ r.e
  length : r.Y ≤ (r.e/2)^2
  charge : r.γ⁻¹ * r.β ≤ r.f
  buffer : (256*r.e+r.f) ≤ r.w.buffer
  output : (r.e+r.f) ≤ r.o
  output_nonneg : 0 ≤ r.o

variable {r : Plan} {d : ℕ} {v : Fin h → UnitaryMatrix m}

theorem edit (hr : Data r g) (d m : ℕ) :
    (ratio d m*r.o)^2 + 4*FullCap.price d m r.b ≤ 2*(window d m r.w).root^2 := by
  have e := mul_le_mul_of_nonneg_left hr.edit (sq_nonneg (ratio d m))
  simp only [window,mul_pow,sq_ratio,FullCap.price] at e ⊢
  linarith only [e]

theorem time (hr : Data r g) (d m : ℕ) : Works (window d m r.w) g :=
  ⟨hr.time.gap,hr.time.upper,hr.time.long,hr.time.wide⟩

theorem root (hr : Data r g) (d m : ℕ) [NeZero d] [NeZero m] :
    0 ≤ (window d m r.w).root := mul_nonneg pos.le hr.root

variable [NeZero m]

theorem smooth [NeZero d] (hr : Data r g) (S : Remedy.Strong v g (FullCap.price d m r.b))
    (hs : Normal r.p (window d m r.w) (ratio d m*r.o) v) : Control (window d m r.w) S.W := by
  intro X hx
  obtain ⟨Y,hy,hq,he⟩ := hs X hx
  have h : Real.sqrt (matrixCoordinateEnergy v X) ≤
      2 * Real.sqrt (matrixCoordinateEnergy S.W X) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (matrixCoordinateEnergy_nonneg _ _)]
    linarith only [S.lower X,matrixCoordinateEnergy_nonneg S.W X]
  refine ⟨Y,hy,?_,Real.sqrt_le_iff.mpr ⟨root hr d m,?_⟩⟩
  · rw [hr.factor] at hq
    linarith only [hq,h]
  linarith only [(Real.sqrt_le_iff.mp he).2,S.upper Y hy,edit hr d m]

open Snap (distance upper energy lower Model)
open Padding (size size_pos L basic)

theorem mixed (hr : Data r g) (d : ℕ) (hm : m ≤ 3*d) :
    8*(window d m r.w).steps*(window d m r.w).root^2 +
      64*CapPrice.budget (window d m r.w) ≤ (window d m r.w).mixed^2 := by
  have h := mul_le_mul_of_nonneg_left hr.approximation (sq_nonneg (ratio d m))
  change 8*r.w.steps*(ratio d m*r.w.root)^2 + _ ≤ (ratio d m*r.w.mixed)^2
  rw [mul_pow,mul_pow]
  linarith only [h,price_le hm r.w]

theorem model [NeZero d] [NeZero h] (hr : Data r g) (hm : m ≤ 3*d)
    (P : MatrixScalarGapPartition W g) (hne : ∀ i, P.E i ≠ 0)
    (he : Control (window d m r.w) W) : Nonempty (Model (window d m r.w) W) := by
  obtain ⟨t,hf,hb⟩ := weighted (time hr d m) P hne he
  obtain ⟨a⟩ := t.classify
  refine ⟨⟨size m t.S,size_pos,L m t.S,basic,ShortPad.algebra a,?_,?_⟩⟩
  · intro X hx hxe
    obtain ⟨Z,hz,hn,hd⟩ := distance a hx
    refine ⟨Z,hz,hn,hd.trans (Real.sqrt_le_iff.mpr ⟨mul_nonneg pos.le hr.mixed,?_⟩)⟩
    rw [Snap.short,hf,hb]
    have hi := (upper W (window d m r.w).steps X).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hxe).2 (Nat.cast_nonneg _))
    linarith only [hi,mixed hr d hm]
  intro X hx hn
  have hd := energy a hx hn
  rw [Snap.short,hf,hb] at hd
  have ht : 2 ≤ (window d m r.w).steps := by
    unfold Window.steps
    exact le_self_pow₀ (by norm_num) (by omega)
  exact (lower W ht _).trans hd

end
end MIPStar.Connes.RaceMatch
