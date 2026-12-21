import Deprecated.Connes.Phase3Gap.Dual
import Deprecated.Connes.Phase3Gap.ThinBraid
import Deprecated.Connes.Phase3Gap.ThinSaber
import Deprecated.Connes.Phase3Gap.Recenter
import Deprecated.Connes.Phase3Gap.NewForce

/-! Read the table using weighted chords. Keep the premise for a focused
attempt separate from the conversion of a moved-row layout. -/
namespace MIPStar.Connes.Phase3Gap.Radius
open Square Crown Tradeoff Weft
noncomputable section
variable {d k r l t : ℕ} {ε : ℝ} {T : Rect d k}
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem first (s : Attempt Braid.Frame.table T ε) (ht : size T = 1)
    (q : 2^27*ε ≤ tiny r) : Witness (tiny r) := by
  have m := FlowBraid.mirror_all s
  have p := FlowBraid.charge_pos s
  have z := s.frame.origin_large ht (by linarith only [q,s.pos,tiny_one r])
  apply Dual.braid m p (ThinBraid.small s) z
  push_cast
  linarith only [q,s.pos]

open BlockBias in
theorem fromSaber (s : Attempt Saber.table T ε) (ht : size T = 1)
    (q : 2^47*ε ≤ tiny r) : Witness (tiny r) := by
  have m := FlowSaber.mirror_all s
  have p := FlowSaber.charge_pos s
  have z := s.frame.origin_large ht (by linarith only [q,s.pos,tiny_one r])
  obtain ⟨S,hs,u,v⟩ := Recenter.restore_cycle m p (ThinSaber.small s)
    (by linarith only [z])
  have z' : 31/64 ≤ size (echo S) := by rw [echo_size hs]; norm_num
  apply Dual.saber u (Sectors.fee_nonneg p) v z'
  unfold Sectors.fee
  push_cast
  linarith only [q,s.pos]

theorem braidRows {s : Layout 51 l t} (g : s.Valid Braid.Frame.table) :
    Forces (s.board Braid.Frame.table) 15 := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := Tight.recover g u ht
  apply first (Six.attempt q) w
  have p : 2^28*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))
  linarith only [p]

theorem saberRows {s : Layout 50 l t} (g : s.Valid Saber.table) :
    Forces (s.board Saber.table) 35 := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := Tight.recover g u ht
  apply fromSaber (Six.attempt q) w
  have p : 2^48*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))
  linarith only [p]

theorem saberBase : Forces Single13x8.baseBoard 32 := by
  intro d k r T ε u ht he
  apply fromSaber (Six.attempt (Six.source (c:=Saber.table) u)) ht
  have p : 2^45*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))
  linarith only [p]

theorem braidBase : Forces Single14x8.baseBoard 12 := by
  intro d k r T ε u ht he
  apply first (Six.attempt (Six.source (c:=Braid.Frame.table) u)) ht
  have p : 2^25*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))
  linarith only [p]

#print axioms braidRows
#print axioms saberRows
#print axioms braidBase
#print axioms saberBase
end
end MIPStar.Connes.Phase3Gap.Radius
