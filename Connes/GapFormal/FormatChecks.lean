import Connes.GapFormal.WireDraw
import Connes.GapFormal.WireComparison

/-! Dinur/paper/costscaleprice.tex. The 23 visible probabilities
are exact even though the two endpoints share 19 formats. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
variable [Nonempty F]

namespace Protocol
variable (e : Protocol X Y F)

variable {L I J : Type} [Fintype I] [Fintype J] [DecidableEq F]
  (d : Decoder.Addresses X Y L L I J Weight F)

/-- Compute the uniform prefix stage distribution on the format indices (sec:scaleprice). -/
lemma stage_mass (i : Format) :
    Sampler.stages.E (fun j => if stage j = i then 1 else 0) = profile .short i := by
  have iff : style i = .short ↔ 3 ≤ i.val ∧ i.val < 21 := by fin_cases i <;> decide
  simp only [profile,iff]
  split
  · rename_i h
    let j : Fin 18 := ⟨i.val-3,by omega⟩
    have he : stage j = i := Fin.ext (by simp only [stage,j]; omega)
    rw [Draw.E,sum_eq_single j]
    · simp [he,Sampler.stages,Draw.uniform,fraction]
    · intro k _ hne
      have e : stage k ≠ i := fun eq => hne (Fin.ext
        (Nat.add_right_cancel (congrArg Fin.val (eq.trans he.symm))))
      simp [e]
    · simp
  · rename_i h
    have e (j : Fin 18) : stage j ≠ i := by
      intro hi
      have g := congrArg Fin.val hi
      simp only [stage] at g
      omega
    simp only [e,if_false,Draw.const]

/-- Compute the non-prefix style probabilities by averaging the two address types
(sec:scaleprice). -/
lemma first_mass (i : Format) :
    (((if (0:Format) = i then (1:ℝ) else 0)+(if (21:Format) = i then 1 else 0))/2 =
      profile .line i) ∧
    (((if (1:Format) = i then (1:ℝ) else 0)+(if (22:Format) = i then 1 else 0))/2 =
      profile .batch i) ∧
    ((if (2:Format) = i then (1:ℝ) else 0) = profile .full i) := by
  fin_cases i <;> norm_num [profile,style,fraction,Fin.ext_iff] <;> simp

omit [Fintype F] [Nonempty F] in
/-- Each original address law contributes half the symmetric address average (sec:scaleprice). -/
lemma address_mix (g : Site X Y → ℝ) :
    d.anchors.sample.E (fun z => g (d.anchors.addr z)) =
    (d.α.E (fun x => g (.inl x))+d.β.E (fun y => g (.inr y)))/2 := by
  change d.order.E _ = _
  rw [d.order_E]
  simp only [Decoder.Addresses.anchors,Bool.false_eq_true,if_false,if_true,Draw.const]

/-- The actual sampler realizes the prescribed format profile (sec:scaleprice). -/
theorem profile_law : (e.sampler d).menu.Profile kind := by
  intro s i
  let v := fun j : Format => if j = i then (1:ℝ) else 0
  have m : ∀ p : Draw (Prompt X Y F), push p.w kind i = p.E (fun x => v (kind x)) := by
    intro p
    simpa [v,Draw.E] using (push_expect p.w kind v)
  rw [m]
  cases s
  · simp only [sampler,Sampler.menu,Sampler.loc,localTests,Draw.bind_E,Draw.map_E,line,kind,
      Draw.const]
    rw [address_mix d (fun a => v (a.elim (fun _ => 0) (fun _ => 21)))]
    simpa only [Sum.elim_inl,Sum.elim_inr,Draw.const] using (first_mass i).1
  · simp only [sampler,Sampler.menu,Sampler.loc,localTests,Draw.bind_E,Draw.map_E,batch,kind,
      Draw.const]
    rw [address_mix d (fun a => v (a.elim (fun _ => 1) (fun _ => 22)))]
    simpa only [Sum.elim_inl,Sum.elim_inr,Draw.const] using (first_mass i).2.1
  · simp only [sampler,Sampler.menu,Sampler.fullSide,Draw.map_E,full,kind,Draw.const]
    exact (first_mass i).2.2
  · simp only [sampler,Sampler.menu,Sampler.shortSide,Draw.map_E,Draw.product_E,short,
    kind,Draw.const]
    exact stage_mass i

/-- The actual verifier accepts on the passive pilot pairs (sec:scaleprice). -/
theorem passive : (e.sampler d).Passive e.verify := by
  intro i x y hx hy b c
  obtain ⟨u,_,rfl⟩ := preimage (p:=e.batches) (f:=batch i) hx
  obtain ⟨v,_,rfl⟩ := preimage (p:=e.batches) (f:=batch i) hy
  exact e.pilot i u v b c

end Protocol
#print axioms Protocol.stage_mass
#print axioms Protocol.profile_law
#print axioms Protocol.passive
end MIPStar.GapFormal.ScalePrice.Wire
