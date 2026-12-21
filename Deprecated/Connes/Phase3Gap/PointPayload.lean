import Deprecated.Connes.Phase3Gap.Payload
import Deprecated.Connes.Phase3Gap.PointForce

/-! Charge the enclosing game directly at the four-generator tolerance. -/
namespace MIPStar.Connes.Phase3Gap
open Square Crown Tradeoff.Single
open Mux (Meter)
variable {a b n m : ℕ} {p : Plan a b n m} {c : Weft.Play n m}
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def point_price (r b : ℕ) := r + (b+16)
def point_loss (r b w : ℕ) := point_price r b * 2 + w

theorem point_bound [NeZero a] [NeZero b] {r z w : ℕ}
    (hw : a*b ≤ 2^w) (v : p.Valid c)
    (f : Point.Forces c z) (h : ¬ Point.Witness (tiny r)) :
    (p.cgame c).qValue ≤ 1 - tiny (point_loss r z w) := by
  change (p.cgame c).toGame.qValue ≤ _
  rw [← (p.labels c).q_eq]
  apply (p.played c).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : Fin a → Meter Reply d := fun x => ⟨P x,hp x⟩
  let Q' : Fin b → Meter Reply k := fun y => ⟨Q y,hq y⟩
  have hm := miss_bound (p:=p) (c:=c) (r:=point_price r z) (w:=w) (NeZero.pos a)
    (NeZero.pos b) hw S.corr_isProb (sub_le_comm.mp e.le)
  obtain ⟨T',P'',Q'',hn,he⟩ := first_layer (grid p c v) (p.board c) (fun _ => id)
    (fun _ => id) (G:=p.played c) (fun _ _ _ _ => rfl) S.corr_isProb
    (r:=point_price r z) (w:=w) (by unfold point_price; omega) hm P' Q' hr ht
  apply h
  have all : ∀ i j, j ∈ c.choices i → covers p full i j :=
    fun _ _ _ => ⟨trivial,Or.inr ⟨trivial,trivial,trivial,trivial⟩⟩
  apply f (payload he all) hn
  rw [← mul_assoc]
  apply le_trans _ (show 2^16*tiny (point_price r z) ≤ tiny (r+z) from
    tiny_mul (by unfold point_price; omega))
  exact mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le

theorem point_upgrade [NeZero a] [NeZero b] {r z w b₀ : ℕ}
    (old : Result (p.cgame c) a b b₀) (hw : a*b ≤ 2^w) (v : p.Valid c)
    (f : Point.Forces c z) (h : ¬ Point.Witness (tiny r)) :
    Result (p.cgame c) a b (point_loss r z w) := by
  have q := point_bound hw v f h
  exact ⟨old.valid,old.nX,old.nY,old.nA,old.nB,old.weights,old.co,q,
    q.trans_lt (sub_lt_self _ (tiny_pos _))⟩

#print axioms point_upgrade
end MIPStar.Connes.Phase3Gap
