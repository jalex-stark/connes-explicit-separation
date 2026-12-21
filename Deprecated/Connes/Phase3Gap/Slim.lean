import Connes.Phase3Gap.Slim
import Deprecated.Connes.Phase3Gap.BundleSound

/-! Declarations formerly in `Connes.Phase3Gap.Slim` that no main theorem uses. -/

/-! Encode the optional payload of a single magic square. An unused
outcome needs a single label. Codecs can vary with the question. -/
namespace MIPStar.Connes.Phase3Gap.Slim
open Square Crown Amplify
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {q r l t n m w i z : ℕ} (o : Shape q r l t) (p : Plan q r n m) (c : Weft.Play n m)

variable {o p c} [NeZero q] [NeZero r]

theorem miss (hw : q*r ≤ 2^w) {C : Corr (Fin q) (Fin r) (Fin l) (Fin t)} (hc : C.IsProb)
    (hs : 1 - (game o p c).toGame.winProb C ≤ tiny (loss i z w))
    (x : Fin q) (y : Fin r) :
    missProb (game o p c).toGame C x y ≤ 2^w * tiny (price i z * 2 + w) := by
  have hp := positive o p c
  have h := Square.at_le (fun i j => mul_nonneg ((game o p c).toGame.μ_nonneg i j)
    (Square.miss_nonneg (G:=(game o p c).toGame) hc i j)) x y
  rw [Square.all_misses hp.ne' hc,Game.μ,uniform,div_mul_eq_mul_div,one_mul,div_le_iff₀ hp] at h
  apply h.trans
  rw [mul_comm,total]
  exact mul_le_mul (by exact_mod_cast hw) hs
    (sub_nonneg.mpr ((game o p c).toGame.winProb_le_one hc)) (by positivity)

variable [NeZero l] [NeZero t]

theorem bound (hw : q*r ≤ 2^w) (v : p.Valid c) (f : Weft.Forces c z)
    (g : ¬ Witness (tiny i)) : (game o p c).qValue ≤ 1 - tiny (loss i z w) := by
  change (game o p c).toGame.qValue ≤ _
  apply (game o p c).toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! bad
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ :=
    Mux.asymmetric (A:=Fin q) (B:=Fin r) (α:=Fin l) (β:=Fin t) S
  let P' : Fin q → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let R' : Fin r → Meter (Fin t) k := fun y => ⟨R y,hr y⟩
  have hm := miss (o:=o) (p:=p) (c:=c) (i:=i) (z:=z) hw
    S.corr_isProb (sub_le_comm.mp bad.le)
  obtain ⟨U,A,B,hu,he⟩ := first_layer (grid p c v) (p.board c) o.left.decode
    o.right.decode (G:=(game o p c).toGame) (spec _ _ _) S.corr_isProb
    (r:=price i z) (w:=w) (by unfold price; omega) hm P' R' hc ht
  apply g
  have all : ∀ x y, y ∈ c.choices x → covers p full x y :=
    fun _ _ _ => ⟨trivial,Or.inr ⟨trivial,trivial,trivial,trivial⟩⟩
  apply f (payload he all) hu
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (214:ℝ)*281 ≤ 2^16)
    (tiny_pos _).le) (tiny_mul (by unfold price; omega))

theorem close [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (hw : q*r ≤ 2^w) (v : p.Valid c) (a : o.left.Safe p.left) (b : o.right.Safe p.right)
    (f : Weft.Forces c z) (g : ¬ Witness (tiny i)) :
    Bundle.Result (game o p c) q r l t (loss i z w) := by
  have hco := perfect o p c hj hc hg a b
  have hq := bound (o:=o) hw v f g
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms bound
#print axioms close
end MIPStar.Connes.Phase3Gap.Slim
