import Connes.Phase3Wing.TwillMix
import Connes.Phase3Wing.PlumGame
import Connes.Phase3Wing.Block

/-! Reject a finite strategy by extracting a strategy for the original
rectangular game. Only the second square uses paths of length three. -/
namespace MIPStar.Connes.Phase3Wing.PlumGrid
open Twill Square Phase3Gap Plum Matrix AltPort Finset Crown Amplify Mux
open Tradeoff.SingleRect (embedJ embedK face_embedJ reply_embedK)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16384
variable {a d k : ℕ} {T : Rect d k}

theorem reject {P : Slot → Meter I d} {Q : Slot → Meter K k}
    (fb : Refutes scheme a)
    (E : Errors live PlumGrid.payload P Q T (58100*tiny (a+16))) (ht : size T = 1) : False := by
  have scale : 58100*tiny (a+16) ≤ tiny a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (58100:ℝ) ≤ 2^16) (tiny_pos _).le).trans
      (tiny_mul (by omega))
  let X : Fin (49 * 2) → Obs _ := fun i =>
    (P (x (Pack.place i))).obs (embedJ ∘ Pack.fold (Pack.branch i))
  let R : Clip.Bits 60 _ := fun j => (Q (y j)).obs embedK
  have hu : ∀ q ∈ Clip.rules scheme, ∀ i t, q.accept i t = false →
      size (Trit.face (X q.x) i * T * Trit.reply (R q.y) t) ≤ tiny a := by
    intro q hq i t bad
    rw [face_embedJ,reply_embedK]
    obtain ⟨u0, hu0⟩ := Pack.fold_surj (Pack.branch q.x) i
    have hpair := Pack.rect_bad scheme hq (a:=u0) (b:=t) (by rw [hu0,bad])
    have hc := layout _ hpair.1
    have hhit := E.hit (x (Pack.place q.x)) (y q.y) hc
      (Pack.fold (Pack.branch q.x)) id i t (by
        intro a0 b0 ha0 hb0
        change b0 = t at hb0
        simp only [PlumGrid.payload,PlumGrid.first,PlumGrid.last]
        exact (Pack.rect_bad scheme hq (by rw [ha0,hb0,bad])).2)
    have hid : ((Q (y q.y)).post id).P t = (Q (y q.y)).P t := by
      simp [Meter.post,Meter.bunch]
    rw [hid] at hhit
    exact hhit.trans scale
  exact fb (X:=X) (Q:=R) ht hu

def cost (i j : J) : ℕ :=
  if active (inner.x i) (inner.y j) then 1 else 3

theorem centers : Schedule inner active cost 22 3 21 := by
  unfold Schedule
  decide +kernel

theorem extract {P : Site → Meter (I × I) d} {Q : Site → Meter (I × K) k}
    (ha : 6 ≤ a) (fb : Refutes scheme a) (ht : size T = 1)
    (u : Errors active (inner.check PlumGrid.payload) P Q T (98*tiny (a+16)))
    (t : Echo active (inner.check PlumGrid.payload) P Q T (207/2*tiny (a+16))) : False := by
  let δ := tiny (a+16)
  have nn : 0 ≤ δ := (tiny_pos _).le
  have v : 2^22*δ ≤ tiny 0 := tiny_mul (by omega)
  have big : 1000*((22:ℕ) * (207/2*δ:ℝ)) ≤ 1 := by
    apply le_trans _ (v.trans (tiny_one _))
    norm_num
    linarith only [nn]
  have price : Phase3Small.Orbit.drift ((22:ℕ)*(207/2*δ:ℝ)) ((3:ℕ)*(207/2*δ:ℝ))
      ((21:ℕ)*(207/2*δ:ℝ))+72*(207/2*δ)+3*(98*δ) ≤ 58100*δ := by
    unfold Phase3Small.Orbit.drift Phase3Small.Orbit.cost
    norm_num
    linarith only [nn]
  obtain ⟨U,A,B,hU,j⟩ := centers.send t.links paths u ht big price
  exact reject fb j hU

theorem bound (ha : 6 ≤ a) (fb : Refutes scheme a) :
    game.qValue ≤ 1 - tiny ((a+16)*2+4) := by
  change game.toGame.qValue ≤ _
  apply game.toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! bad
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ :=
    Mux.asymmetric (A:=I) (B:=I) (α:=Fin 54) (β:=Fin 31) S
  let P' : I → Meter (Fin 54) d := fun x => ⟨P x,hp x⟩
  let R' : I → Meter (Fin 31) k := fun y => ⟨R y,hr y⟩
  have hm := sum_miss (G:=game.toGame) (r:=a+16) (w:=4) positive
    (by rw [total]; norm_num) unit_weights S.corr_isProb (sub_le_comm.mp bad.le)
  obtain ⟨U,P'',R'',hu,he,ec⟩ := Twill.first_layer outer (inner.check PlumGrid.payload) (recv (alice left) 54)
    (recv (bob right) 31) (G:=game.toGame) spec S.corr_isProb
    (r:=a+16) (by omega) hm P' R' hc ht
  exact extract ha fb hu he ec

#print axioms reject
#print axioms extract
#print axioms bound
end
end MIPStar.Connes.Phase3Wing.PlumGrid
