import Connes.Phase3Wing.TwillBridge
import Connes.Phase3Gap.FiveSound
import Connes.Phase3Gap.PointForce

/-! Charge the enclosing game directly at the four-generator tolerance. -/
namespace MIPStar.Connes.Phase3Gap.Five
open Square Crown Amplify
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {n m d k r b : ℕ} {T : Rect d k} {δ : ℝ} {v : V}
  {P : Site → Meter Reply d} {R : Site → Meter Reply k}
  {p : Plan 10 10 n m} {c : Weft.Play n m}

def reach_budget (r b : ℕ) := r + (b + 23)
def reach_bits (r b : ℕ) := reach_budget r b * 2 + 5

theorem reach_extract (lay : p.Valid c) (hx : p.repA = rep) (hy : p.repB = rep)
    (ok : ∀ i j, j ∈ c.choices i → covers p reach i j) (f : Point.Forces c b)
    (ht : size T = 1) (s : Errors (outer.pass full) (wrap (p.check c)) P R T
      (98*tiny (reach_budget r b))) (ec : Phase3Wing.Twill.Echo (outer.pass full)
      (wrap (p.check c)) P R T (207/2*tiny (reach_budget r b))) : Point.Witness (tiny r) := by
  let g := grid p c lay
  let δ := tiny (reach_budget r b)
  have u : Errors reach (g.check (p.board c)) (fun x => P (slot x))
      (fun y => R (slot y)) T (98*δ) := restrict s
  have t : Phase3Wing.Twill.Echo reach (g.check (p.board c)) (fun x => P (slot x))
      (fun y => R (slot y)) T (207/2*δ) := by
    refine ⟨ec.pos,?_⟩
    intro i j h f g ok b
    apply ec.send (slot i) (slot j) ⟨trivial,h⟩ f g _ b
    intro x y valid
    apply ok
    simpa only [wrap,active_slot,Bool.true_and,if_true,number_slot] using valid
  have nn : 0 ≤ δ := (tiny_pos _).le
  have v : 2^23*δ ≤ tiny (r+b) := tiny_mul (by unfold reach_budget; omega)
  have big : 5000*(2*(207/2*δ)) ≤ 1 := by
    apply le_trans _ (v.trans (tiny_one _))
    linarith only [nn]
  have cost : 212*(207/2*δ)+72*(207/2*δ)+3*(98*δ) ≤ 29700*δ := by linarith only [nn]
  have pth := connected g hx hy
  have route : g.Covers (g.indirect reach) := by
    refine ⟨fun x i => ?_,fun j y => ?_⟩
    · exact ⟨(x,g.y i),rfl,rfl,pth.first x i,pth.first x i,pth.first x i⟩
    · exact ⟨(g.x j,y),rfl,rfl,pth.last j y,pth.last j y,pth.last j y⟩
  obtain ⟨U,A,B,hU,j⟩ := Phase3Wing.Twill.bridged u t.links route t.links
    (fun x y => pth.first _ y) ht big cost
  apply f (payload j ok) hU
  exact le_trans (by linarith only [nn]) v

theorem reach_bound (lay : p.Valid c) (hx : p.repA = rep) (hy : p.repB = rep)
    (ok : ∀ i j, j ∈ c.choices i → covers p reach i j) (f : Point.Forces c b)
    (h : ¬ Point.Witness (tiny r)) :
    (game (p.check c)).qValue ≤ 1 - tiny (reach_bits r b) := by
  let v := p.check c
  change (game v).toGame.qValue ≤ _
  apply (game v).toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ := Mux.asymmetric (A:=Q) (B:=Q) (α:=A) (β:=A) S
  let P' : Q → Meter A d := fun x => ⟨P x,hp x⟩
  let R' : Q → Meter A k := fun y => ⟨R y,hr y⟩
  have hm := Phase3Wing.Twill.sum_miss (G:=(game v).toGame) (r:=reach_budget r b) (w:=5)
    (by rw [total]; norm_num) (by rw [total]; norm_num) (uniform v)
    S.corr_isProb (sub_le_comm.mp e.le)
  obtain ⟨U,P'',R'',hu,he,ec⟩ := Phase3Wing.Twill.first_layer outer (wrap v) (fun _ => decode)
    (fun _ => decode) (G:=(game v).toGame) (spec v) S.corr_isProb
    (r:=reach_budget r b) (by unfold reach_budget; omega) hm P' R' hc ht
  exact h (reach_extract lay hx hy ok f hu he ec)

theorem reach_close [NeZero n] [NeZero m] {G : Type} [Group G] {j : G} (hj : j ≠ 1)
    (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (lay : p.Valid c) (hx : p.repA = rep) (hy : p.repB = rep)
    (ok : ∀ i j, j ∈ c.choices i → covers p reach i j) (f : Point.Forces c b)
    (h : ¬ Point.Witness (tiny r)) :
    Result (game (p.check c)) (reach_bits r b) := by
  obtain ⟨E,_,_,_,S,hS⟩ := Tradeoff.Single.perfect_strat p c hj hc hg
  have hco := perfect (v:=p.check c) hj hc S hS
  have hq := reach_bound lay hx hy ok f h
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,
    hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms reach_extract
#print axioms reach_close
end
end MIPStar.Connes.Phase3Gap.Five
