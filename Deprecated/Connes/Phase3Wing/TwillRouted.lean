import Connes.Phase3Wing.TwillRouted
import Deprecated.Connes.Phase3Wing.Block
import Deprecated.Connes.SkewSwing
import Deprecated.Connes.Phase3Gap.Bridge
import Deprecated.Connes.BlockWing.SpanCheck
import Deprecated.Connes.Phase3Small.Capture

/-! Declarations formerly in `Connes.Phase3Wing.TwillRouted` that no main theorem uses. -/

/-! Use the rectangular raw-amplitude obstruction directly after the
single-square transport in Phase3Gap.Wing. -/
namespace MIPStar.Connes.Phase3Wing.Twill.Route
open Phase3Gap
open Square Matrix AltPort Finset Mux Crown Tradeoff.SingleRect
noncomputable section
variable {QA QB h w d k : ℕ} {T : Rect d k} {δ : ℝ}
  {p : Plan QA QB h w} {s : Pack.Layout h w}

theorem reject {a : ℕ}
    {P : SlotA QA → Meter I d} {Q : SlotB QB → Meter K k}
    (v : p.Valid s) (fb : Refutes s a)
    (E : Errors ((grid v).pass full) (p.board s) P Q T (98*tiny (a+7))) (ht : size T = 1) :
    False := by
  have scale : 98*tiny (a+7) ≤ tiny a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (98:ℝ) ≤ 2^7) (tiny_pos _).le).trans
      (tiny_mul (by omega))
  let X : Fin (h * 2) → Obs _ := fun i =>
    (P (p.x (Pack.place i))).obs (embedJ ∘ Pack.fold (Pack.branch i))
  let R : Clip.Bits w _ := fun j => (Q (p.y j)).obs embedK
  have hu : ∀ q ∈ Clip.rules s, ∀ i t, q.accept i t = false →
      size (Trit.face (X q.x) i * T * Trit.reply (R q.y) t) ≤ tiny a := by
    intro q hq i t bad
    rw [face_embedJ, reply_embedK]
    obtain ⟨u0, hu0⟩ := Pack.fold_surj (Pack.branch q.x) i
    have hpair := Pack.rect_bad s hq (a:=u0) (b:=t) (by rw [hu0,bad])
    have hc := v.all _ hpair.1
    have hhit := E.hit (p.x (Pack.place q.x)) (p.y q.y) ⟨trivial,hc⟩
      (Pack.fold (Pack.branch q.x)) id i t (by
        intro a0 b0 ha0 hb0
        change b0 = t at hb0
        simp only [Plan.board,v.first,v.last]
        exact (Pack.rect_bad s hq (by rw [ha0,hb0,bad])).2)
    have hid : ((Q (p.y q.y)).post id).P t = (Q (p.y q.y)).P t := by
      simp [Meter.post,Meter.bunch]
    rw [hid] at hhit
    exact hhit.trans scale
  exact fb (X:=X) (Q:=R) ht hu

theorem bound [NeZero QA] [NeZero QB] {a u : ℕ}
    (ha : 5 ≤ a) (hw : QA * QB ≤ 2 ^ u) (v : p.Valid s) (fb : Refutes s a) :
    (p.cgame s).qValue ≤ 1 - tiny ((a + 7) * 2 + u) := by
  change (p.cgame s).toGame.qValue ≤ _
  rw [← (p.labels s).q_eq]
  apply (p.played s).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : Fin QA → Meter ReplyA d := fun x => ⟨P x,hp x⟩
  let Q' : Fin QB → Meter ReplyB k := fun y => ⟨Q y,hq y⟩
  have hm := sum_miss (G:=p.played s) (r:=a+7) (w:=u)
    (by have a0 := NeZero.pos QA; have b0 := NeZero.pos QB; rw [p.played_total]; positivity)
    (by rw [p.played_total]; exact_mod_cast hw) (fun _ _ => rfl)
    S.corr_isProb (sub_le_comm.mp e.le)
  obtain ⟨T',P'',Q'',hn,he,_⟩ := Twill.first_layer (grid v) (p.board s) (fun _ => id)
    (fun _ => id) (G:=p.played s) (fun _ _ _ _ => rfl) S.corr_isProb
    (r:=a+7) (by omega) hm P' Q' hr ht
  exact reject v fb he hn

end
end MIPStar.Connes.Phase3Wing.Twill.Route
