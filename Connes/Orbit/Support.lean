module

public import Connes.Orbit.Gradient

@[expose] public section
/-!
# Affine constraints and exact averaging over the second algebra

A constraint for every unitary b survives the adaptive walk. Once the
endpoint has small energy, project towards B and use a finite frame
of B. Its twirl is central so has zero pairing with the original test.
-/
namespace MIPStar.Connes.Orbit

open Matrix Microstate ConnesALT ConnesRound Block ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} {Y Z Z' : CMatrix d}
  {v w : UnitaryMatrix d} {δ r m : ℝ}

def Support (B : Alg d) (Y : CMatrix d) (u : ℝ) (Z : CMatrix d) : Prop :=
  ∀ b : UnitaryMatrix d, b.val ∈ B → u ≤ Block.ip Y (act b Z)

variable {u : ℝ}

omit [NeZero d] in
theorem midpoint (hz : Support B Y u Z) (hz' : Support B Y u Z') :
    Support B Y u (WordPush.blend Z Z') := by
  intro b hb
  rw [WordPush.blend,act_scale,map_add,Block.ip_smul,Block.ip_add]
  linarith only [hz b hb,hz' b hb]

theorem transfer (hz : Support B Y u Z) (h : hsNorm (Z-Z') ≤ δ) :
    Support B Y (u-hsNorm Y*δ) Z' := by
  intro b hb
  linarith only [slope Y b h,hz b hb]

theorem annihilate (h : Support B Y u Z) (hz : Z ∈ B) (hy : E (Block.Z B) Y = 0) :
    u ≤ 0 := by
  obtain ⟨F⟩ := exists_frame B
  have ht : F.twirl Z ∈ Block.Z B :=
    memZ.mpr ⟨F.twirl_mem hz,fun _ hb => F.twirl_comm Z hb⟩
  have zero : Block.ip Y (F.twirl Z) = 0 := by
    rw [ip_comm,← E_pair (Block.Z B) ht,hy,Block.ip,mul_zero,tr_zero]
  rw [← zero,F.twirl_pair]
  exact F.le_mean fun i => h ⟨_,(F.unit i).2⟩ (F.unit i).1

theorem center (Q : Resolution B) (hq : ∀ z ∈ Block.Z B, IsSelfAdjoint z → Q.scalar z)
    (x : Q.I → M d) (ha : ∀ k, (x k)ᴴ = x k)
    (hx : ∀ k, Block.ip (Q.p k) (x k) = 0) :
    E (Block.Z B) (pinch Q x) = 0 := by
  have hc : IsSelfAdjoint (E (Block.Z B) (pinch Q x)) := by
    change (E (Block.Z B) (pinch Q x))ᴴ = E (Block.Z B) (pinch Q x)
    rw [← E_adj, pinch_adj Q x ha]
  apply (q_eq_zero _).mp
  rw [← ip_self,E_pair (Block.Z B) (E_mem (Block.Z B) _)]
  exact pinch_pair Q x hx (hq _ (E_mem (Block.Z B) _) hc)

end
end MIPStar.Connes.Orbit
