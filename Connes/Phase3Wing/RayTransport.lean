import Connes.Phase3Wing.RayFirst
import Connes.Phase3Gap.PointTransport

/-! Start all existing second stages at a reduced price. -/
namespace MIPStar.Connes.Phase3Wing.Ray
open Phase3Small Square Crown Weft
open Phase3Small.Tide (positive amp enough)
open Double (Readout Roles Test Plan)
open Phase3Small.Mask (played)
open Mux (Meter)
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a a₀ : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

def Offer (w : Mask) (q : Double.Test) (c : Board n m) (a : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {δ : ℝ} {v : Aligned w.p q T (88*δ)},
    Beam.Profile v → 0 ≤ δ → Mask.Deep w v → size T = 1 → 858000*δ ≤ 1 →
      ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (a*δ))

theorem lift {δ : ℝ} (D : Pack w (s.board o) T δ)
    (offer : Offer w (s.board o) c a₀) (scale : a₀*(72/100)=a)
    (ht : size T = 1) (he : 858000*δ ≤ 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (a*δ)) := by
  obtain ⟨p⟩ := Sector.peak D.s.rates
  have e : energy D.s.rates ≤ 4*δ^2 := by linarith only [D.cost,D.sp,sq_nonneg D.β]
  obtain ⟨j⟩ := transfer_exists (Beam.gauge D.s p) p (Lantern.fine _ _) ht (by
    linarith only [he,D.s.pos,Sector.shift_le D.s p e])
  have hl : 0 ≤ 72/100*δ := mul_nonneg (by norm_num) D.s.pos
  obtain ⟨x,y,z,hz,⟨t⟩⟩ := offer (D.profile p j) hl (D.deep p j) j.norm
    (by linarith only [he,D.s.pos])
  rw [← mul_assoc,scale] at t
  exact ⟨x,y,z,hz,⟨t⟩⟩

variable [NeZero N] [NeZero M]

end
end MIPStar.Connes.Phase3Wing.Ray
