import Deprecated.Connes.Phase3Gap.BundleSound
import Deprecated.Connes.Phase3Gap.PointForce

/-! Charge the enclosing game directly at the four-generator tolerance. -/
namespace MIPStar.Connes.Phase3Gap.Bundle
open Square Crown Amplify
open Tradeoff.Single (Reply Plan)
open Mux (Meter)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

variable {q r a b l t n m d k e w z i : ℕ} {o : Shape q r a b l t}
  {p : Plan a b n m} {c : Weft.Play n m} {T : Rect d k}

def point_budget (i z e : ℕ) := i+z+(25+e)
def point_bits (i z e w : ℕ) := point_budget i z e*2+w

theorem point_extract (h : Valid o p c e) (f : Point.Forces c z) (ht : size T = 1)
    {P : Site q → Meter Reply d} {Q : Site r → Meter Reply k}
    (s : Errors (o.grid.pass full) (wrap o (p.check c)) P Q T (281*tiny (point_budget i z e))) :
    Point.Witness (tiny i) := by
  let g := grid p c h.layout
  have u : Errors o.reach (g.check (p.board c)) (fun x => P (o.left.slot x))
      (fun y => Q (o.right.slot y)) T (281*tiny (point_budget i z e)) := restrict _ s
  have a0 := (tiny_pos (point_budget i z e)).le
  have v : 2^25*tiny (point_budget i z e) ≤ tiny (i+z) := tiny_mul (by unfold point_budget; omega)
  have big : 5000*(2*(3*(283/200*(281*tiny (point_budget i z e))))) ≤ 1 := by
    apply le_trans _ (v.trans (tiny_one _))
    linarith only [a0]
  rcases h.center with direct|long
  · have point_price : 254*(283/200*(281*tiny (point_budget i z e))) +
        72*(283/200*(281*tiny (point_budget i z e))) + 3*(281*tiny (point_budget i z e)) ≤
        131000*tiny (point_budget i z e) := by linarith only [a0]
    obtain ⟨U,A,B,hU,j⟩ := bridged u u.links h.paths u.links direct ht
      (by linarith only [a0,big]) point_price
    apply f (payload j h.checks) hU
    exact le_trans (by linarith only [a0]) v
  · have v' : 2^27*tiny (point_budget i z e) ≤ tiny (i+z) := tiny_mul (by unfold point_budget; omega)
    have point_price : 254*(3*(283/200*(281*tiny (point_budget i z e)))) +
        72*(283/200*(281*tiny (point_budget i z e))) + 3*(281*tiny (point_budget i z e)) ≤
        334000*tiny (point_budget i z e) := by linarith only [a0]
    obtain ⟨U,A,B,hU,j⟩ := bridged u u.links h.paths u.links.hop
      (fun x y => h.paths.first _ y) ht big point_price
    apply f (payload j h.checks) hU
    exact le_trans (by linarith only [a0]) v'

variable [NeZero q] [NeZero r]

theorem point_miss (hw : q*r ≤ 2^w) {C : Corr (Fin q) (Fin r) (Fin l) (Fin t)} (hc : C.IsProb)
    (hs : 1 - (game o p c).toGame.winProb C ≤ tiny (point_bits i z e w))
    (x : Fin q) (y : Fin r) :
    missProb (game o p c).toGame C x y ≤ 2^w * tiny (point_budget i z e * 2 + w) := by
  have hp := positive o p c
  have h := Square.at_le (fun i j => mul_nonneg ((game o p c).toGame.μ_nonneg i j)
    (Square.miss_nonneg (G:=(game o p c).toGame) hc i j)) x y
  rw [Square.all_misses hp.ne' hc,Game.μ,uniform,div_mul_eq_mul_div,one_mul,div_le_iff₀ hp] at h
  apply h.trans
  rw [mul_comm,total]
  exact mul_le_mul (by exact_mod_cast hw) hs
    (sub_nonneg.mpr ((game o p c).toGame.winProb_le_one hc)) (by positivity)

theorem point_bound [NeZero l] [NeZero t] (hw : q*r ≤ 2^w) (h : Valid o p c e) (f : Point.Forces c z)
    (g : ¬ Point.Witness (tiny i)) :
    (game o p c).qValue ≤ 1 - tiny (point_bits i z e w) := by
  change (game o p c).toGame.qValue ≤ _
  apply (game o p c).toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! bad
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ :=
    Mux.asymmetric (A:=Fin q) (B:=Fin r) (α:=Fin l) (β:=Fin t) S
  let P' : Fin q → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let R' : Fin r → Meter (Fin t) k := fun y => ⟨R y,hr y⟩
  have hm := point_miss (o:=o) (p:=p) (c:=c) (i:=i) (z:=z) (e:=e) hw
    S.corr_isProb (sub_le_comm.mp bad.le)
  obtain ⟨U,P'',R'',hu,he⟩ := first_layer o.grid (wrap o (p.check c)) o.left.decode
    o.right.decode (G:=(game o p c).toGame) (spec _ _ _) S.corr_isProb
    (r:=point_budget i z e) (w:=w) (by unfold point_budget; omega) hm P' R' hc ht
  exact g (point_extract h f hu he)

theorem point_close [NeZero l] [NeZero t] [NeZero a] [NeZero b] [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (hw : q*r ≤ 2^w) (h : Valid o p c e) (f : Point.Forces c z)
    (g : ¬ Point.Witness (tiny i)) :
    Result (game o p c) q r l t (point_bits i z e w) := by
  have hco := perfect o p c hj hc hg h.left h.right
  have hq := point_bound hw h f g
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms point_extract
#print axioms point_close
end
end MIPStar.Connes.Phase3Gap.Bundle
