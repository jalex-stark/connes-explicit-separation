import Deprecated.Connes.Phase3Gap.Six
import Deprecated.Connes.Phase3Gap.TightForces
import Deprecated.Connes.FocusFold65Cycles
import Deprecated.Connes.CarryTrade

/-! The sharper common normalization applies unchanged to any valid row move.
For the unmoved Fold65 program we use the focused reading, with the sum of
the sixteen squared error bounds controlling any restricted bit. -/
namespace MIPStar.Connes.Phase3Gap.Six
open Square Crown Weft Tradeoff Finset
noncomputable section
variable {n m t l d k r : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

theorem braidRows {s : Layout 51 l t} (g : s.Valid Braid.Frame.table) :
    Forces (s.board Braid.Frame.table) 25 := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := Tight.recover g u ht
  apply braid q w
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

theorem saberRows {s : Layout 50 l t} (g : s.Valid Saber.table) :
    Forces (s.board Saber.table) 50 := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := Tight.recover g u ht
  apply saber q w
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

def plain (n : ℕ) : Layout n n 0 := ⟨id,fun i => Fin.elim0 i,Sum.inl⟩

def source (u : Weft.Trial ((plain n).board c) T ε) : Square.Trial c T ε :=
  ⟨u.P,u.Q,u.pos,fun x y hy a b bad => by
    have h : y ∈ ((plain n).board c).choices x := by
      simpa [Layout.board,Layout.choices,plain] using hy
    exact u.test x y h a b (((plain n).compare c x y hy a b).trans bad)⟩

theorem saberBase : Forces Single13x8.baseBoard 47 := by
  intro d k r T ε u ht he
  exact saber (source (c:=Saber.table) u) ht he

theorem braidBase : Forces Single14x8.baseBoard 22 := by
  intro d k r T ε u ht he
  exact braid (source (c:=Braid.Frame.table) u) ht he

theorem total (s : Square.Trial c T ε) (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) :
    Energy.Budget T (s.P x) (s.Q y) (c.check x y) (ε/8) := by
  unfold Energy.Budget
  apply le_trans (b:=∑ _i : I, ∑ _j : I, (ε/32)^2)
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split
    · exact sq_nonneg _
    · rename_i he
      have e := s.test _ _ h i j (Bool.eq_false_iff.mpr he)
      exact pow_le_pow_left₀ (AltPort.rectHSNorm_nonneg _ _) (by linarith only [e]) 2
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

def attempt (s : Square.Trial c T ε) : Attempt c T (ε/4) where
  P := s.P
  Q := s.Q
  pos := div_nonneg s.pos (by norm_num)
  test x y h a b mask _ hp := by
    rw [show ε/4/2 = ε/8 by ring]
    exact Square.restricted (total s x y h) (div_nonneg s.pos (by norm_num)) a b mask hp

theorem foldBase : Forces Single17x12.baseBoard 0 := by
  intro d k r T ε u ht he
  apply focused_at (b:=14) (attempt (source (c:=Fold65.table) u))
    Fold65.Fine.direct (by norm_num) (by decide) ht
  apply le_trans (b:=tiny (r+(0+13))/4) (div_le_div_of_nonneg_right he (by norm_num))
  rw [show tiny (r+14) = (1/2:ℝ)*tiny (r+(0+13)) by
    unfold tiny; rw [show r+14 = r+(0+13)+1 by omega,pow_succ,mul_comm]]
  linarith only [tiny_pos (r+(0+13))]

#print axioms braidRows
#print axioms saberRows
#print axioms braidBase
#print axioms saberBase
#print axioms foldBase
end
end MIPStar.Connes.Phase3Gap.Six
