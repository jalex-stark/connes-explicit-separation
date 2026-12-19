import Connes.Phase3Wing.HeddleBridge
import Connes.Phase3Wing.HeddleScore
import Connes.Phase3Wing.TwillBundle

/-! Nested squares with a moved-row payload. The outer game may merge
equivalent reports. Routing and the first-row condition suffice for the
finite-dimensional estimate. -/
namespace MIPStar.Connes.Phase3Wing.Heddle.Bundle
open Square Crown Amplify Phase3Gap Phase3Gap.Bundle
open Tradeoff.Single (Reply Plan)
open Mux (Meter)
open Twill (Echo)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

variable {q r a b A B l t n m d k e w i : ℕ} {o : Shape q r a b A B}
  {p : Plan a b l (m+t)} {s : Weft.Layout n l t} {c : Board n m}
  {T : Rect d k} {C : ℝ}

def fee (e : ℕ) : ℝ := if 2 ≤ e then 735720 else 296880

theorem minimum (e : ℕ) (pc : 8 ≤ C) : 1035000 ≤ fee e*C := by
  unfold fee
  split <;> linarith only [pc]

theorem weak_extract (h : Routed o p (s.board c) e)
    (g : s.Valid c) (x : Single p s c) (read : Point.Reading c C) (pc : 8 ≤ C)
    (ht : size T = 1) {P : Site q → Meter Reply d} {Q : Site r → Meter Reply k}
    (err : Errors (o.grid.pass full) (wrap o (p.check (s.board c))) P Q T (98*amp i (fee e) C))
    (ec : Echo (o.grid.pass full) (wrap o (p.check (s.board c))) P Q T (207/2*amp i (fee e) C)) :
    Point.Witness (tiny i) := by
  let y := s.board c
  let j := grid p y h.layout
  let δ := amp i (fee e) C
  have u : Errors o.reach (j.check (p.board y)) (fun z => P (o.left.slot z))
      (fun z => Q (o.right.slot z)) T (98*δ) := restrict _ err
  have v : Echo o.reach (j.check (p.board y)) (fun z => P (o.left.slot z))
      (fun z => Q (o.right.slot z)) T (207/2*δ) := Twill.Bundle.restrict_echo ec
  have hp : 0 < fee e*C := by linarith only [minimum e pc]
  have nn : 0 ≤ δ := Heddle.pos _ hp
  rcases h.center with direct|long
  · have big : 10000*(207/2*δ) ≤ 1 := by
      rw [← mul_assoc]
      exact small _ hp (by linarith only [minimum e pc])
    have cost : 212*(207/2*δ)+7746*δ ≤ fee e/10*δ := by
      unfold fee
      split <;> linarith only [nn]
    obtain ⟨U,L,R,hU,j1,j2⟩ := bridge u v.links h.paths v.links direct ht big cost
    obtain ⟨_,_,_,hz,⟨z⟩⟩ := forward g x j1 j2 h.checks le_rfl hU
    apply read z hz
    rw [show 10*(fee e/10*δ) = fee e*δ by ring]
    exact (scale i hp).le
  · have big : 10000*(3*(207/2*δ)) ≤ 1 := by
      rw [← mul_assoc,← mul_assoc]
      apply small _ hp
      rw [fee,if_pos long]
      linarith only [pc]
    have cost : 212*(3*(207/2*δ))+7746*δ ≤ fee e/10*δ := by
      rw [fee,if_pos long]
      linarith only [nn]
    obtain ⟨U,L,R,hU,j1,j2⟩ := bridge u v.links h.paths v.links.hop
      (fun a b => h.paths.first (p.repA a) b) ht big cost
    obtain ⟨_,_,_,hz,⟨z⟩⟩ := forward g x j1 j2 h.checks le_rfl hU
    apply read z hz
    rw [show 10*(fee e/10*δ) = fee e*δ by ring]
    exact (scale i hp).le

variable [NeZero q] [NeZero r] [NeZero A] [NeZero B]

theorem weak_bound (h : Routed o p (s.board c) e)
    (g : s.Valid c) (x : Single p s c) (read : Point.Reading c C) (pc : 8 ≤ C)
    (hb : (q:ℝ)*r*(fee e*C)^2 ≤ (2:ℝ)^w) (bad : ¬ Point.Witness (tiny i)) :
    (game o p (s.board c)).qValue ≤ 1 - tiny (2*i+w) := by
  let y := s.board c
  change (game o p y).toGame.qValue ≤ _
  apply (game o p y).toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! high
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ :=
    Mux.asymmetric (A:=Fin q) (B:=Fin r) (α:=Fin A) (β:=Fin B) S
  let P' : Fin q → Meter (Fin A) d := fun x => ⟨P x,hp x⟩
  let R' : Fin r → Meter (Fin B) k := fun y => ⟨R y,hr y⟩
  obtain ⟨U,L,W,hu,he,ec⟩ := Heddle.capture o.grid (wrap o (p.check y)) o.left.decode
    o.right.decode (G:=(game o p y).toGame) (spec _ _ _) S.corr_isProb (positive _ _ _)
    (r:=i) (a:=fee e) (C:=C) (b:=w) (by rw [total]; exact hb)
    (by linarith only [minimum e pc]) (uniform _ _ _) (sub_le_comm.mp high.le) P' R' hc ht
  exact bad (weak_extract h g x read pc hu he ec)

variable [NeZero a] [NeZero b] [NeZero l] [NeZero (m+t)] {G : Type} [Group G] {j : G}

theorem weak_close {R : Relation l} {S : Relation (m+t)}
    (ok : Compatible (s.board c) R S)
    (left : o.left.SafeAs R p.left) (right : o.right.SafeAs S p.right)
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good (s.board c))
    (h : Routed o p (s.board c) e) (g : s.Valid c) (x : Single p s c)
    (read : Point.Reading c C) (pc : 8 ≤ C)
    (hb : (q:ℝ)*r*(fee e*C)^2 ≤ (2:ℝ)^w) (bad : ¬ Point.Witness (tiny i)) :
    Result (game o p (s.board c)) q r A B (2*i+w) := by
  have hco := weak_perfect o p _ ok hj hc hg left right
  have hq := weak_bound h g x read pc hb bad
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra z
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid z).symm.trans hco)

theorem point_close
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good (s.board c))
    (h : Valid o p (s.board c) e) (g : s.Valid c) (x : Single p s c)
    (read : Point.Reading c C) (pc : 8 ≤ C)
    (hb : (q:ℝ)*r*(fee e*C)^2 ≤ (2:ℝ)^w) (bad : ¬ Point.Witness (tiny i)) :
    Result (game o p (s.board c)) q r A B (2*i+w) := by
  have hco := perfect o p _ hj hc hg h.left h.right
  have z : Routed o p (s.board c) e := ⟨h.layout,h.paths,h.center,h.checks⟩
  have hq := weak_bound z g x read pc hb bad
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra z
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid z).symm.trans hco)

#print axioms weak_extract
#print axioms weak_close
#print axioms point_close
end
end MIPStar.Connes.Phase3Wing.Heddle.Bundle
