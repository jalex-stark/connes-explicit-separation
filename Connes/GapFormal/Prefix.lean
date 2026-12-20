import Connes.GapFormal.WidthCode
import Connes.Dinur.BridgePath.Family

/-! Dinur/paper/schedules.tex. Allocate two depths in one binary tree.
Only cardinalities and prefix hits matter, so any allocation works. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgeFiber BridgePath
open scoped Classical

/-- O ordinary prompts have t-bit prefixes. F extra prompts use distinct r-bit words outside
those cylinders. Unused words can be decoded arbitrarily (sec:schedules). -/
structure Prefix (O F : Type) (t r : ℕ) where
  short : O → Bits t
  long : F → Bits r
  dec : Bits r → O ⊕ F
  hit : ∀ o w, (∀ i : Fin t, ∀ h : t ≤ r, w (Fin.castLE h i) = short o i) →
    dec w = .inl o
  exact_hit : ∀ z, dec (long z) = .inr z

variable {O F : Type} {t r : ℕ}

/-- Prefix-free allocation from the two integer inequalities used in the binary schedule, with no
enumeration of a large codebook (sec:schedules). -/
theorem prefix_exists [Fintype O] [Fintype F] [Nonempty O] [Nonempty F]
    (hr : t ≤ r) (ho : Fintype.card O ≤ 2^t)
    (hf : Fintype.card F ≤ (2^t-Fintype.card O) * 2^(r-t)) :
    Nonempty (Prefix O F t r) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (ho.trans (bits_card t).ge)
  let R := {u : Bits t // u ∉ Set.range s}
  have hR : Fintype.card R = 2^t-Fintype.card O := by
    rw [show Fintype.card R = _ from Fintype.card_subtype_compl (fun x => x ∈ Set.range s)]
    rw [bits_card, show Fintype.card {x // x ∈ Set.range s} = Fintype.card O from
      Fintype.card_range s]
  have hc : Fintype.card F ≤ Fintype.card (R × Bits k) := by
    rw [Fintype.card_prod,hR,bits_card]
    simpa only [Nat.add_sub_cancel_left] using hf
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let z : F → Bits (t+k) := fun v => Fin.append (e v).1.1 (e v).2
  let head : Bits (t+k) → Bits t := fun w i => w (Fin.castAdd k i)
  have hhead (v : F) : head (z v) = (e v).1.1 := by
    funext i
    exact Fin.append_left _ _ i
  have hz : Function.Injective z := by
    intro a b h
    apply e.injective
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [← hhead, ← hhead, h]
    · funext i
      simpa only [z,Fin.append_right] using congrFun h (Fin.natAdd t i)
  let dec := fun w => if head w ∈ Set.range s then Sum.inl (Function.invFun s (head w))
    else Sum.inr (Function.invFun z w)
  refine ⟨⟨s,z,dec,?_,?_⟩⟩
  · intro o w he
    have hw : head w = s o := funext fun i => he i hr
    simp only [dec,hw,Set.mem_range_self,if_true,Function.leftInverse_invFun s.injective o]
  · intro v
    have hn : head (z v) ∉ Set.range s := by rw [hhead]; exact (e v).1.2
    simp only [dec,if_neg hn,Function.leftInverse_invFun hz v]

#print axioms prefix_exists
end MIPStar.GapFormal.Affine
