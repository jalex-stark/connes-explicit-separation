import Connes.Phase3Gap.Slim
import Connes.Phase3Wing.TwillPayload

/-! Charge the enclosing game directly at the four-generator tolerance. -/
namespace MIPStar.Connes.Phase3Wing.Twill.Slim
open Square Crown Phase3Gap Amplify Phase3Gap.Slim
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {q r l t n m w i z : ℕ} {o : Shape q r l t} {p : Plan q r n m} {c : Weft.Play n m}
variable [NeZero q] [NeZero r]

def point_price (i z : ℕ) := i + (z+14)
def point_loss (i z w : ℕ) := point_price i z * 2 + w

variable [NeZero l] [NeZero t]

theorem point_bound (hw : q*r ≤ 2^w) (v : p.Valid c) (f : Point.Forces c z)
    (g : ¬ Point.Witness (tiny i)) : (game o p c).qValue ≤ 1 - tiny (point_loss i z w) := by
  change (game o p c).toGame.qValue ≤ _
  apply (game o p c).toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! bad
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ :=
    Mux.asymmetric (A:=Fin q) (B:=Fin r) (α:=Fin l) (β:=Fin t) S
  let P' : Fin q → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let R' : Fin r → Meter (Fin t) k := fun y => ⟨R y,hr y⟩
  have hm := sum_miss (G:=(game o p c).toGame) (r:=point_price i z) (w:=w)
    (positive o p c) (by rw [total]; exact_mod_cast hw) (uniform o p c)
    S.corr_isProb (sub_le_comm.mp bad.le)
  obtain ⟨U,A,B,hu,he,ec⟩ := Twill.first_layer (grid p c v) (p.board c) o.left.decode
    o.right.decode (G:=(game o p c).toGame) (spec _ _ _) S.corr_isProb
    (r:=point_price i z) (by unfold point_price; omega) hm P' R' hc ht
  apply g
  have all : ∀ x y, y ∈ c.choices x → covers p full x y :=
    fun _ _ _ => ⟨trivial,Or.inr ⟨trivial,trivial,trivial,trivial⟩⟩
  apply f (ec.payload he all) hu
  exact le_trans (show 32*(98*tiny (point_price i z)+4*(207/2*tiny (point_price i z))) ≤
    2^14*tiny (point_price i z) by linarith only) (tiny_mul (by unfold point_price; omega))

theorem point_close [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (hw : q*r ≤ 2^w) (v : p.Valid c) (a : o.left.Safe p.left) (b : o.right.Safe p.right)
    (f : Point.Forces c z) (g : ¬ Point.Witness (tiny i)) :
    Phase3Gap.Bundle.Result (game o p c) q r l t (point_loss i z w) := by
  have hco := perfect o p c hj hc hg a b
  have hq := point_bound (o:=o) hw v f g
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms point_close
end MIPStar.Connes.Phase3Wing.Twill.Slim
