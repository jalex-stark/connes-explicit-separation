import Connes.GapFormal.RimAxis

/-! costpacked.tex. Absolute bias 16/27 for each fixed nonzero scalar and index. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]

variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

/-- Bound the fraction of positions shared with another assigned subset (sec:packed). -/
lemma sparse {j k : Index} (h : j ≠ k) :
    (U Diag).E (fun i => flag (C.slot j i ∈ C.slots k)) ≤ 16/27 := by
  simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
  rw [C.visit j (fun t => flag (t ∈ C.slots k)),sum_flag _ (fun t => t ∈ C.slots k),
    filter_mem_eq_inter]
  have l : (((C.slots j ∩ C.slots k).card):ℝ) ≤ 29 := by exact_mod_cast C.overlap j k h
  linarith only [l]

namespace Vectors

omit [Fintype F] in
/-- Bound the first mask bias for each fixed index and nonzero multiplier (sec:packed). -/
theorem conditional (hd : Balanced d) (j : Index) {a : F} (ha : a ≠ 0)
    {x : V} (hx : x ≠ 0) :
    |(U Diag).E (fun i => (U V).E
      (fun v => phase (P.form (W.first P d j i a v) x)))| ≤ 16/27 := by
  by_cases k : ∃ l : F, l • W.w j = x
  · obtain ⟨l,rfl⟩ := k
    have h : l ≠ 0 := fun e => hx (by rw [e,zero_smul])
    simp only [special,Draw.const]
    exact axis hd (mul_ne_zero h ha)
  by_cases g : ∃ i, expansion F W.w (active C.slots (C.slot j i)) x
  · obtain ⟨i,m⟩ := g
    obtain ⟨r,_,n,t⟩ := other_index (C.belongs j i) m k
    refine (average_abs _ _).trans (le_trans ?_ (sparse (C:=C) n.symm))
    refine Draw.mono _ fun s => ?_
    by_cases e : C.slot j s ∈ C.slots r
    · rw [yes e]
      exact (average_abs _ _).trans_eq (by simp only [phase_abs,Draw.const])
    · have he : ¬expansion F W.w (active C.slots (C.slot j s)) x :=
        fun hn => e (belongs_direction.mp (t _ (W.free _ _) hn))
      rw [vanish W P d j s ha he,abs_zero,no e]
  · simp only [fun i => vanish W P d j i ha (not_exists.mp g i),Draw.const,abs_zero]
    norm_num

end Vectors
#print axioms Vectors.conditional
end MIPStar.GapFormal.ScalePrice.Incidence
