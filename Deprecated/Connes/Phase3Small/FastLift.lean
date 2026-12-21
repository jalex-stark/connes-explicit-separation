import Connes.Phase3Small.FastLift
import Deprecated.Connes.Phase3Small.Flow

/-! Declarations formerly in `Connes.Phase3Small.FastLift` that no main theorem uses. -/

/-! A normalized transport interface with direct bit measurements. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix AltPort
open Win (sign colsign gray)
open Wide (lo hi jump backjump ne locate band holds band_sum phase sign_rule)
open Nine (round_left round_right times factor modulus)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Snap T ε)

open Mux (Meter mass)
open Shift (start)
open Nine (size_pull)
open Duo (Site edge)
open Finset

namespace Flow

theorem origin (ht : size T = 1) (he : 5000*ε ≤ 1) :
    499/1000 ≤ size (start g) := by
  have h := sum_le_sum (s:=univ) fun a _ =>
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (g.size_le (gray a)) 2
  rw [total,ht,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have t : 1/2 ≤ size (g.atC 0) + 5*ε := by
    have hn : 0 ≤ size (g.atC 0) := rectHSNorm_nonneg _ _
    have hp := g.pos
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    norm_num at h
    linarith
  exact show 499/1000 ≤ size (g.atC 0) by linarith

#print axioms origin
end Flow
variable {δ : ℝ} {g : Snap T ε} {A B : Type} [Fintype A] [Fintype B]

namespace FastLift
variable (r : FastLift g)

theorem norm : size r.state = 1 := Mux.unit_size (by linarith only [r.lower])

end FastLift

theorem fast_exists (g : Snap T ε) (ht : size T = 1) (he : 5000*ε ≤ 1) :
    Nonempty (FastLift g) := by
  obtain ⟨m⟩ := Flow.available g
  exact ⟨⟨m,Flow.origin g ht he⟩⟩

#print axioms fast_exists

end
end MIPStar.Connes.Phase3Small
