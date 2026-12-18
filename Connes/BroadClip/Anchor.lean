module

public import Connes.BroadClip.Path

@[expose] public section
/-! The anchor cut is SlopeCut.advance with a retained endpoint. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis Ramp
open HighStart (Stage)
open OnePull (propagate)
open Refine (Channel)
open Aperture (Seed)
open Climb (imageBound row)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
variable {β M e m u γ ν ρ C a : ℝ} {c : Channel U β} {s : Seed c n γ 3}

theorem anchor (f : Pulse.Profile c) (r : Stage s j M e C) (hg : 0 < γ)
    (z : SlopeCut.Step γ β e m u a) (hs : 1 ≤ (1-2*(M+m))*growth 7) :
    ∃ r' : Stage s (j+1) (M+m) u (C+a), ∃ t, 1-2*m ≤ t ∧
      ∀ i, r'.P i = matrixSpectralCut (c.F (r.P i)) t := by
  have edge : 0 < 1-2*m := by linarith only [z.edge]
  have hr : 0 < row γ := by unfold row; positivity
  have hsum := r.row hg
  have hG := Moment.effects c r.P (fun i => (r.proj i).nonneg)
    (fun i => (r.proj i).le_one) hr hsum
  have ht := Pulse.estimate f r.P r.proj hr hsum r.energy
  let Y := fun i => c.F (r.P i)
  have hv (i : Fin n) : 0 ≤ Y i := c.pos _ (r.proj i).nonneg
  have hy (i : Fin n) : Y i ≤ 1 := Pulse.map_le c (r.proj i).le_one
  have hu : (∑ i, matrixCoordinateEnergy U (Y i)) + ∑ i, Pulse.variance (Y i)/2 ≤
      Pulse.activeBudget e (imageBound γ β) (row γ*β) := by
    unfold Pulse.activeBudget at ht ⊢
    unfold Y imageBound
    linarith only [ht,hG]
  have hz := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => matrixCoordinateEnergy_nonneg U (Y i))
  have hb : 0 ≤ Pulse.activeBudget e (imageBound γ β) (row γ*β) :=
    (add_nonneg hz (Finset.sum_nonneg fun i _ =>
      div_nonneg (Pulse.variance_nonneg (hv i) (hy i)) (by norm_num))).trans hu
  obtain ⟨t,hint,hE⟩ := SlopeCut.choose_cut Y (fun i => (hv i).isSelfAdjoint.isHermitian)
    hv hy U z.pos z.edge z.next ((mul_le_mul hu hG hz hb).trans z.spectral)
  let Q := fun i => matrixSpectralCut (Y i) t
  have hp (i : Fin n) : IsStarProjection (Q i) :=
    matrixSpectralCut_isStarProjection (hv i).isSelfAdjoint.isHermitian _
  have high (i : Fin n) : (1-2*m) • Q i ≤ c.F (r.P i) :=
    (smul_le_smul_of_nonneg_right hint.1 (hp i).nonneg).trans
      (Refine.cut_scale (hv i) (edge.trans_le hint.1))
  refine ⟨⟨Q,hp,hE,?_,add_nonneg r.nonneg z.pos.le,hs,fun i =>
    propagate (hp i) r.nonneg r.edge.le z.pos.le (r.propagated i) (high i)⟩,t,hint.1,fun i => rfl⟩
  have hm : 0 < m/8 := div_pos z.pos (by norm_num)
  refine (Cooling.common c r.P r.proj hm hint.2).trans (add_le_add r.coverage ?_)
  rw [inv_mul_le_iff₀ hm]
  rw [← Finset.sum_div] at hu
  unfold Y at hu hz
  linarith only [hu,hz,z.coverage]

structure Tail (γ β K M e C D Y C' m u a k A : ℝ) : Prop where
  anchor : SlopeCut.Step γ β e m u a
  little : 1 ≤ (1-2*(M+m))*growth 7
  pos : 0 < D
  edge : 0 < 1-2*D
  small : 1 ≤ (1-2*(M+D))*growth 7
  scale : 0 ≤ k
  slope : 3/2 ≤ k*((1-2*m)-(1-2*D))
  cap : k^2*imageBound γ β ≤ A
  path : Path β K A (row γ) u (C+a) 0 Y C'

variable {K D Y C' k A : ℝ}

theorem finish (f : Pulse.Profile c) (g : PairBound c K) (hK : 0 ≤ K)
    (r : Stage s j M e C) (hg : 0 < γ) (t : Tail γ β K M e C D Y C' m u a k A) :
    Nonempty (Stage s (j+1) (M+D) Y C') := by
  obtain ⟨r',v,hv,hq⟩ := anchor f r hg t.anchor t.little
  let Z := fun i => c.F (r.P i)
  have hz (i : Fin n) : 0 ≤ Z i := c.pos _ (r.proj i).nonneg
  have he : (∑ i, matrixCoordinateEnergy U (Z i)) ≤ imageBound γ β :=
    Moment.effects c r.P (fun i => (r.proj i).nonneg) (fun i => (r.proj i).le_one)
      (by unfold row; positivity) (r.row hg)
  have w : Window U Z (1-2*D) (1-2*m) k A :=
    ⟨hz,t.edge,t.scale,t.slope,
      (mul_le_mul_of_nonneg_left he (sq_nonneg k)).trans t.cap⟩
  have hl (i : Fin n) : leak (lower (Z i) (1-2*m) k) (r'.P i) = 0 := by
    rw [hq,leak,mul_assoc,lower_zero (Z i) t.scale hv,mul_zero]
    simp [normalizedTrace]
  let B : Batch U (wall Z (1-2*m) k) (row γ) u (C+a) 0 :=
    ⟨r'.P,r'.proj,r'.row hg,r'.energy,r'.coverage,by simp [wall,hl]⟩
  obtain ⟨Q,hp,hE,hc,hp'⟩ := follow (guard f g hK w) w B t.path
  exact ⟨Q,hp,hE,hc,add_nonneg r.nonneg t.pos.le,t.small,fun i =>
    propagate (hp i) r.nonneg r.edge.le t.pos.le (r.propagated i) (hp' i)⟩

end MIPStar.Connes.BroadClip
