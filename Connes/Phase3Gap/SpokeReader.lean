import Connes.Phase3Gap.RushReader
import Connes.Phase3Gap.SpokeWalk
import Connes.Phase3Gap.SlowTurn

/-! The two large calculations use the original signed and unsigned
evaluations. Carry the final inequalities, then close the cube relation.
After restoring the two and three sheets the norm is exactly √(3/2). -/
namespace MIPStar.Connes.Phase3Gap.SpokeReader
open Square Crown Crest Tradeoff Weft BlockBias AltPort
noncomputable section
variable {d k r l t : ℕ} {ε η : ℝ} {T Z : Rect d k}
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem normalize {u : Fin 27 → U d} {v : Fin 27 → U k}
    (z : 153/125 ≤ size Z) (h : ∀ i, Step η Z Z (u i) (v i))
    (w : ∀ i : Fin 41, AtVec Z η (read u (words i)) (target (-1) i))
    (q : η ≤ 153/125 * tiny r) : Witness (tiny r) := by
  have p : 0 < size Z := by linarith
  let a : ℂ := ((size Z)⁻¹ : ℝ)
  have j : ‖a‖ = (size Z)⁻¹ := by
    rw [show a = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
  have l : ‖a‖ * η ≤ tiny r := by
    rw [j,inv_mul_le_iff₀ p]
    exact q.trans (mul_le_mul_of_nonneg_right z (tiny_pos _).le)
  refine ⟨d,k,a • Z,u,v,?_,?_,?_⟩
  · rw [rectHSNorm_smul,j]
    exact inv_mul_cancel₀ p.ne'
  · exact fun i => ((h i).scale a).mono l
  · intro i
    rw [Matrix.sub_mul]
    exact ((w i).scale a).mono l

theorem convert {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Moves Z η (RushSaber.fee i) (X i) (Y i)) (p : 0 ≤ η)
    (g : RushSaber.Inputs (Bound Z η) X (-1))
    (z : 499/1000 ≤ size Z) (q : 33500000*η ≤ tiny r) : Witness (tiny r) := by
  obtain ⟨S,hs,a,u,v⟩ := Spin.whole m p g z
  have b := Combine.merge m p g hs a v
  have h := SlowTurn.result m p g hs a v
  have c := Spoke.full p (Spoke.half p b)
  have step := Spoke.rows u p
  have base := (Combine.bounds b p).1
  have ep := Panels.trip (by positivity) (Panels.pair (by positivity) base)
  rw [← Fare.rescale] at ep
  have n : 153/125 ≤ size (Cyclic.State (echo S)) := by
    apply (sq_le_sq₀ (by norm_num) (rectHSNorm_nonneg _ _)).mp
    rw [Cyclic.State,Six.mass,echo_size hs]
    norm_num
  apply normalize (u:=Crest.expand (Cyclic.Lift (Saber.restore (Saber.lampFree X))))
    (v:=Crest.expand (Cyclic.Lift (Saber.restore (Saber.lampFree Y))))
    (η:=((41000000:ℕ):ℝ)*η) n
  · intro i
    exact (Spoke.allMirrors step p i).weaken (by decide) p
  · exact Spoke.walk step ep p h c
  · push_cast
    linarith only [p,q]

theorem sharp (s : Attempt Saber.table T ε) (ht : size T = 1)
    (q : 33500000*ε ≤ tiny r) : Witness (tiny r) := by
  have z : 499/1000 ≤ size s.Z := by
    have a : 1/2 ≤ size s.Z+32*ε := s.frame.concentrated ht
    linarith only [a,q,s.pos,tiny_one r]
  exact convert (RushSaber.mirror_all s) s.pos (RushSaber.small s) z q

theorem first (s : Attempt Saber.table T ε) (ht : size T = 1)
    (q : 2^25*ε ≤ tiny r) : Witness (tiny r) :=
  sharp s ht (by linarith only [q,s.pos])

theorem saberRows {s : Layout 50 l t} (g : s.Valid Saber.table) :
    Forces (s.board Saber.table) 11 :=
  Phase3Weft.forces (a:=25) g (by decide) first

theorem saberBase : Forces Single13x8.baseBoard 10 := by
  intro d k r T ε u ht he
  apply first (Six.attempt (Six.source (c:=Saber.table) u)) ht
  have p : 2^23*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))
  linarith only [p]

#print axioms sharp
#print axioms saberRows
#print axioms saberBase
end
end MIPStar.Connes.Phase3Gap.SpokeReader
