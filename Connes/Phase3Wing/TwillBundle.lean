import Connes.Phase3Gap.BranchLayer
import Connes.Phase3Wing.TwillBridge

/-! Stronger extraction needs only the routing data. The two closing
theorems use either safe encodings or equivalence classes of replies. -/
namespace MIPStar.Connes.Phase3Wing.Twill.Bundle
open Square Crown Amplify Phase3Gap Phase3Gap.Bundle
open Tradeoff.Single (Reply Plan)
open Mux (Meter)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

variable {q r a b l t n m d k e w z i : ℕ} {o : Shape q r a b l t}
  {p : Plan a b n m} {c : Weft.Play n m} {T : Rect d k}

def point_budget (i z e : ℕ) := i+z+(23+min 1 e)
def point_bits (i z e w : ℕ) := point_budget i z e * 2+w

theorem restrict_echo {δ : ℝ} {v : Test (Fin a) (Fin b) Reply Reply}
    {P : Site q → Meter Reply d} {Q : Site r → Meter Reply k}
    (s : Echo (o.grid.pass full) (wrap o v) P Q T δ) :
    Echo o.reach v (fun i => P (o.left.slot i)) (fun j => Q (o.right.slot j)) T δ := by
  refine ⟨s.pos,?_⟩
  intro i j h f g ok b
  apply s.send (o.left.slot i) (o.right.slot j) ⟨trivial,h⟩ f g _ b
  intro x y valid
  apply ok
  simpa only [wrap,Axis.active_slot,Bool.true_and,if_true,Axis.number_slot] using valid

theorem weak_extract (h : Routed o p c e) (f : Point.Forces c z) (ht : size T = 1)
    {P : Site q → Meter Reply d} {Q : Site r → Meter Reply k}
    (s : Errors (o.grid.pass full) (wrap o (p.check c)) P Q T (98*tiny (point_budget i z e)))
    (ec : Echo (o.grid.pass full) (wrap o (p.check c)) P Q T (207/2*tiny (point_budget i z e))) :
    Point.Witness (tiny i) := by
  let g := grid p c h.layout
  let δ := tiny (point_budget i z e)
  have u : Errors o.reach (g.check (p.board c)) (fun x => P (o.left.slot x))
      (fun y => Q (o.right.slot y)) T (98*δ) := restrict _ s
  have t : Echo o.reach (g.check (p.board c)) (fun x => P (o.left.slot x))
      (fun y => Q (o.right.slot y)) T (207/2*δ) := restrict_echo ec
  have nn : 0 ≤ δ := (tiny_pos _).le
  have v : 2^23*δ ≤ tiny (i+z) := tiny_mul (by unfold point_budget; omega)
  have big : 5000*(2*(3*(207/2*δ))) ≤ 1 := by
    apply le_trans _ (v.trans (tiny_one _))
    linarith only [nn]
  rcases h.center with direct|long
  · have cost : 212*(207/2*δ)+72*(207/2*δ)+3*(98*δ) ≤ 29700*δ := by linarith only [nn]
    obtain ⟨U,A,B,hU,j⟩ := Twill.bridged u t.links h.paths t.links direct ht
      (by linarith only [nn,big]) cost
    apply f (payload j h.checks) hU
    exact le_trans (by linarith only [nn]) v
  · have v' : 2^24*δ ≤ tiny (i+z) := tiny_mul (by unfold point_budget; omega)
    have cost : 212*(3*(207/2*δ))+72*(207/2*δ)+3*(98*δ) ≤ 73600*δ := by linarith only [nn]
    obtain ⟨U,A,B,hU,j⟩ := Twill.bridged u t.links h.paths t.links.hop
      (fun x y => h.paths.first _ y) ht big cost
    apply f (payload j h.checks) hU
    exact le_trans (by linarith only [nn]) v'

variable [NeZero q] [NeZero r]

theorem weak_bound [NeZero l] [NeZero t] (hw : q*r ≤ 2^w) (h : Routed o p c e) (f : Point.Forces c z)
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
  have hm := sum_miss (G:=(game o p c).toGame) (r:=point_budget i z e) (w:=w)
    (positive o p c) (by rw [total]; exact_mod_cast hw) (uniform o p c)
    S.corr_isProb (sub_le_comm.mp bad.le)
  obtain ⟨U,P'',R'',hu,he,ec⟩ := Twill.first_layer o.grid (wrap o (p.check c)) o.left.decode
    o.right.decode (G:=(game o p c).toGame) (spec _ _ _) S.corr_isProb
    (r:=point_budget i z e) (by unfold point_budget; omega) hm P' R' hc ht
  exact g (weak_extract h f hu he ec)

theorem weak_close [NeZero l] [NeZero t] [NeZero a] [NeZero b] [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    {R : Relation n} {S : Relation m} (ok : Compatible c R S)
    (left : o.left.SafeAs R p.left) (right : o.right.SafeAs S p.right)
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (hw : q*r ≤ 2^w) (h : Routed o p c e) (f : Point.Forces c z)
    (g : ¬ Point.Witness (tiny i)) :
    Result (game o p c) q r l t (point_bits i z e w) := by
  have hco := weak_perfect o p c ok hj hc hg left right
  have hq := weak_bound hw h f g
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

theorem point_bound [NeZero l] [NeZero t] (hw : q*r ≤ 2^w) (h : Valid o p c e)
    (f : Point.Forces c z) (g : ¬ Point.Witness (tiny i)) :
    (game o p c).qValue ≤ 1 - tiny (point_bits i z e w) :=
  weak_bound hw (e:=e) ⟨h.layout,h.paths,h.center,h.checks⟩ f g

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

#print axioms weak_extract
#print axioms weak_close
#print axioms point_close
end
end MIPStar.Connes.Phase3Wing.Twill.Bundle
