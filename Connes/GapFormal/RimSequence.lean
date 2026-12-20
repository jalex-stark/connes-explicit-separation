import Connes.GapFormal.RimEnergy

/-! costpacked.tex. An assignment of the 54-slot subsets. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {n : ℕ}

/-- Pairwise intersection bound for a sequence of slot sets (sec:packed). -/
def Separated (I : Fin n → Places) : Prop :=
  ∀ i j, i ≠ j → (I i ∩ I j).card ≤ 29

/-- Excess usage count of a label over the chosen linear allowance (sec:packed). -/
def load (I : Fin n → Places) (i : Label) := (∑ j, hit i (I j)) - n*p

/-- Construct separated sets while controlling the total squared positive excess (sec:packed). -/
lemma construct (n : ℕ) (hn : n ≤ 476237004) :
    ∃ I : Fin n → Places, (∀ j, I j ∈ pool) ∧ Separated I ∧
      ∑ i, energy (load I i) ≤ (n:ℝ)*296 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,?_⟩
    simp [load,energy]
  | succ n ih =>
    obtain ⟨I,hI,hk,h⟩ := ih (by omega)
    obtain ⟨s,hs,b⟩ := select (usable I) sdiff_subset (size (by omega) hI) (load I)
    obtain ⟨hs,hj⟩ := legal.mp hs
    let J : Fin (n+1) → Places := Fin.cons s I
    refine ⟨J,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hs
      | succ j => simpa only [J,Fin.cons_succ] using hI j
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [J,Fin.cons_zero,Fin.cons_succ,ne_eq,Fin.succ_inj]
      · exact fun a => (a trivial).elim
      · exact fun _ => by rw [inter_comm]; exact hj _
      · exact fun _ => hj _
      · exact hk _ _
    · have a (i : Label) : load J i = load I i+(hit i s-p) := by
        rw [load,Fin.sum_univ_succ,load,Nat.cast_succ]
        simp only [J,Fin.cons_zero,Fin.cons_succ]
        ring
      simp only [a,Nat.cast_succ]
      linarith only [h,b]

#print axioms construct
end MIPStar.GapFormal.ScalePrice.Incidence
