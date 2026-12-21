import Connes.Phase3Gap.Six
import Deprecated.Connes.Phase3Gap.Triple
import Deprecated.Connes.Phase3Gap.Walk
import Deprecated.Connes.Phase3Gap.Prices
import Deprecated.Connes.EnergyBlocks

/-! Declarations formerly in `Connes.Phase3Gap.Six` that no main theorem uses. -/

/-! Price the residuals and the generator matches separately, then use the
norm of all six copies of the distinguished corner in the denominator. -/
namespace MIPStar.Connes.Phase3Gap.Six
open Square AltPort Finset Matrix Crown
noncomputable section
variable {d k n m r : ℕ} {ε η : ℝ} {Z T : Rect d k} {c : Board n m}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

theorem origin (s : Trial c T ε) (ht : size T = 1) (he : 2048*ε ≤ 1) :
    31/64 ≤ size s.Z := by
  have v (i : I) : size ((s.frame.p 0).P i*T) ≤ size s.Z+32*ε := by
    simpa only [Magic.atC,Obs.E,show Win.gray (Win.gray i) = i by fin_cases i <;> decide] using s.frame.size_le (Win.gray i)
  have e : size T ^ 2 ≤ ∑ _i : I, (size s.Z+32*ε)^2 := by
    rw [Energy.rows (s.frame.p 0) T]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (v i) 2
  rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
  have p := (rectHSNorm_nonneg 1 _).trans (v 0)
  have g : 1/2 ≤ size s.Z+32*ε := by nlinarith only [p,e]
  linarith only [g,he]

theorem convert_seed {X : Fin 48 → U d} {Y : Fin 48 → U k}
    (h : ∀ i, Step (η/16) Z Z (X i) (Y i)) (a : 0 ≤ η)
    (g : Arch.Seed (Crest.Bound Z η 48) X (-1))
    (z : 31/64 ≤ size Z) (q : 2^13*η ≤ tiny r) : Witness (tiny r) := by
  have e := Triple.scheme (show 0 ≤ 2*η by positivity) (Arch.lifted a g)
  have f (i : Fin 24) : Step (7/4*(2*η)) (Narrow.state (Arch.state Z))
      (Narrow.state (Arch.state Z)) (Narrow.tripleX (Arch.reflect X) i)
      (Narrow.tripleX (Arch.reflect Y) i) :=
    (Narrow.match_lift (Arch.match_lift h (by positivity)) (by positivity) i).mono
      (by linarith only [a])
  have t := fun i => Crest.moves (f i)
  have w : 0 ≤ 7/4*(2*η) := by positivity
  apply normalize (u:=Crest.expand (Narrow.tripleX (Arch.reflect X)))
    (v:=Crest.expand (Narrow.tripleX (Arch.reflect Y)))
    (η:=((2728:ℕ):ℝ)*(7/4*(2*η))) (lower z)
  · intro i
    exact (Crest.mirrors t w i).mono (by push_cast; linarith only [w])
  · exact Walk.walk t e w
  · push_cast
    linarith only [q,a]

theorem small {b : ℕ} (h : 11 ≤ b) (q : ε ≤ tiny (r+b)) : 2048*ε ≤ 1 := by
  rw [show (2048:ℝ) = 2^11 by norm_num]
  exact (mul_le_mul_of_nonneg_left q (by positivity)).trans
    ((tiny_mul (k:=0) (by omega)).trans (tiny_one 0))

theorem braid (s : Trial Braid.Frame.table T ε) (ht : size T = 1)
    (he : ε ≤ tiny (r+(22+13))) : Witness (tiny r) := by
  have hm := Braid.Frame.mirror_all s
  have hp := Braid.Frame.limit_pos s
  have v := (Braid.return_to_seed hm hp (Braid.Frame.small s)).2
  refine convert_seed (Y:=Braid.restore (Braid.Frame.partners s)) ?_ (by positivity)
    v (origin s ht (small (by decide) he)) ?_
  · rw [show ((Braid.factor:ℝ)*Braid.Frame.limit ε)/16 =
      ((64:ℕ):ℝ)*Braid.Frame.limit ε by unfold Braid.factor; push_cast; ring]
    exact Prices.braid hm hp
  · rw [show (2:ℝ)^13*((Braid.factor:ℝ)*Braid.Frame.limit ε) = 2^35*ε by
      unfold Braid.factor Braid.Frame.limit; push_cast; ring]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))

open BlockBias in
theorem saber (s : Trial Saber.table T ε) (ht : size T = 1)
    (he : ε ≤ tiny (r+(47+13))) : Witness (tiny r) := by
  have hm := MIPStar.Connes.Saber.mirror_all s
  have hp := MIPStar.Connes.Saber.limit_pos s
  have z := origin s ht (small (by decide) he)
  obtain ⟨S,hs,u,v⟩ := BlockBias.Saber.restore_cycle hm hp (MIPStar.Connes.Saber.small s)
    (by linarith only [z])
  have w := rate_nonneg hp
  have r0 := (BlockBias.Saber.return_to_seed u w v).2
  have z' : 31/64 ≤ size (echo S) := by rw [echo_size hs]; norm_num
  refine convert_seed (Y:=BlockBias.Saber.restore
    (BlockBias.Saber.lampFree (MIPStar.Connes.Saber.partners s))) ?_ (by positivity) r0 z' ?_
  · intro i
    exact (Prices.saber u w i).mono (by
      unfold BlockBias.Saber.factor; push_cast; linarith only [w])
  · rw [show (2:ℝ)^13*((BlockBias.Saber.factor:ℝ)*rate (MIPStar.Connes.Saber.limit ε)) =
        2^60*ε by
      unfold BlockBias.Saber.factor rate MIPStar.Connes.Saber.limit; push_cast; ring]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))

#print axioms origin
#print axioms convert_seed
#print axioms braid
#print axioms saber
end
end MIPStar.Connes.Phase3Gap.Six
