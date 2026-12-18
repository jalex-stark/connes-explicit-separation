module

public import Connes.Weighted.Bundle
public import Connes.Weighted.Propagate

@[expose] public section
/-! From simultaneous prices to a single smoothing block. All errors
are relative to the original projection norm a. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n k : ℕ} [NeZero d] {a e : ℝ} {B : Base d} {X : CMatrix d}

theorem Paid.at_track (h : Paid B n k e X) (he : 0 ≤ e)
    (hp : 0 ≤ X) (hu : X ≤ 1) (j : Track n) :
    Tested B (track B j X) e ∧ IsSelfAdjoint (track B j X) :=
  let m := (sound_track B j).pos hp
  ⟨h.tested j he m ((sound_track B j).le_one hu),m.isSelfAdjoint⟩

theorem Paid.at_start (h : Paid B n k e X) (he : 0 ≤ e)
    (hp : 0 ≤ X) (hu : X ≤ 1) : Tested B X e := by
  have v := (h.at_track he hp hu (0,0)).1
  rwa [track_zero] at v

theorem path_budget_of {r : ℕ} [NeZero r] (hn : n = 2^26)
    (U : Fin r → UnitaryMatrix d) (X : CMatrix d)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a)
    (hp : ∀ i < n, AtGap U (heat U i X) ((budget 5440 a)^2)) :
    AtHeat U n (budget 5410 a) X := by
  subst n
  exact path_budget U X ha hx hp

/-- One block. The three paths are the shears, the five powers from X,
and the five powers from the rotated shear average. -/
theorem Paid.gain (hn : n = 2^26) (h : Paid B n k (budget 5470 a) X) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    hsNorm (X - block B n X) ≤ 1024*Real.sqrt (cost B.G X) + 2*budget 5410 a ∧
    Real.sqrt (cost B.G (block B n X)) ≤
      Real.sqrt (cost B.G X)/256 + 2^86 * budget 5410 a := by
  have v := h.at_track (budget_nonneg _ ha) hp hu
  have hT : AtHeat B.shears n (budget 5410 a) X := by
    apply path_budget_of hn _ _ ha hx
    intro i hi
    obtain ⟨u,m⟩ := v (0,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact u.gapT ha m
  have hX : AtHeat B.powers n (budget 5410 a) X := by
    apply path_budget_of hn _ _ ha hx
    intro i hi
    obtain ⟨u,m⟩ := v (1,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact u.gapH ha m
  have hH : AtHeat B.powers n (budget 5410 a) (B.middle n X) := by
    rw [← mid_eq]
    apply path_budget_of hn _ _ ha (((sound_mid B n).hs X).trans hx)
    intro i hi
    obtain ⟨u,m⟩ := v (2,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact u.gapH ha m
  rw [block_eq]
  apply B.relative_of_heat X (budget_nonneg _ ha) hn.le hT hX hH
  · obtain ⟨u,m⟩ := v (0,Fin.last _)
    exact u.other m (budget_le ha (by decide)) hT.2
  · obtain ⟨u,m⟩ := v (2,Fin.last _)
    exact u.inverse_small m (budget_nonneg _ ha) (budget_le ha (by decide))

#print axioms Paid.gain
end MIPStar.Connes.Weighted
