import Connes.EnergyPick
import Deprecated.Connes.EnergyBlocks

/-! Declarations formerly in `Connes.EnergyPick` that no main theorem uses. -/

/-! ENERGY §2. Transfer a binary event with coefficient one. The estimate
is valid for every common label of two answer maps. -/
namespace MIPStar.Connes.Energy

open Matrix Finset AltPort Square
noncomputable section

variable {d k n m w a : ℕ} {X Y : Type} {T : Rect d k} {P : Obs d} {Q : Obs k}
  {V : I → I → Bool} {ε : ℝ}

theorem from_table (S : FiniteSpec n m 4 4 X Y) {q : Corr (Fin n) (Fin m) I I}
    (hp : q.IsProb) {x : X} {y : Y} (h : (x,y) ∈ S.pairs)
    (hw : S.pairs.length ≤ 2^w) (hl : 1-S.played.winProb q ≤ Crown.tiny (a*2+w))
    (e : ∀ i j, size (P.P i*T*Q.P j)^2 = q (S.x x) (S.y y) i j) :
    Budget T P Q (S.test x y) (Crown.tiny a) := by
  apply le_trans _ (charge S hp h hw hl)
  unfold missProb
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [FiniteSpec.win,h,true_and,e])

theorem hit (Q : Obs k) (f : I → I) (i : I) :
    Q.P i * Q.pick (fun x => f x == f i) = Q.P i := by
  rw [Obs.pick,Q.at_left]
  simp [bit]

#print axioms from_table
end
end MIPStar.Connes.Energy
