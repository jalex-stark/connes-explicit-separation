module

public import Connes.Weft.Part

@[expose] public section
/-! Use the two pins of the added question as a commuting pair of right
mirrors. This controls the change in the first sign when it is read last. -/
namespace MIPStar.Connes.Weft
open Square Matrix Finset
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P R : Obs d} {Q : Obs k} {ε : ℝ}

theorem expand (P : Obs d) (j : J) (v : Bool) :
    part P j v = ∑ a ∈ univ.filter (fun a => sign a j = v), P.P a := by
  simp only [part,Obs.pick,Obs.eval,bit,beq_iff_eq,ite_smul,one_smul,zero_smul,
    Finset.sum_filter]

theorem estimate (j : J) (v : Bool) (b : I)
    (h : ∀ a, sign a j = v → 32*size (P.P a*T*Q.P b) ≤ ε) :
    size (part P j v*T*Q.P b) ≤ ε/16 := by
  have card : (univ.filter (fun a => sign a j = v)).card = 2 :=
    (show ∀ j v, (univ.filter (fun a => sign a j = v)).card = 2 by decide) j v
  rw [expand,Matrix.sum_mul,Matrix.sum_mul]
  refine (size_sum _ _).trans ((sum_le_sum (g := fun _ => ε/32) ?_).trans ?_)
  · exact fun a ha => by linarith only [h a (mem_filter.mp ha).2]
  · rw [sum_const,card,nsmul_eq_mul]
    norm_num
    linarith

theorem separate {j : J} (v : Bool) (b : I)
    (h : ∀ a q, sign a j ≠ sign q j → 32*size (P.P a*T*Q.P q) ≤ ε) :
    Square.Close (ε/16) (part P j v*(T*Q.P b)) (if sign b j = v then T*Q.P b else 0) := by
  rw [← Matrix.mul_assoc]
  split
  · rename_i e
    have id : part P j v + part P j (!v) = 1 := by
      cases v
      · rw [Bool.not_false,add_comm]
        simpa only [Fintype.sum_bool] using part_sum P j
      · simpa only [Bool.not_true,Fintype.sum_bool] using part_sum P j
    have loss := estimate (P := P) (Q := Q) (T := T) (ε := ε) j (!v) b
      (fun a ha => h a b (by rw [ha,e]; simp))
    apply Square.Close.symm
    rw [Square.Close,show T*Q.P b - part P j v*T*Q.P b = part P j (!v)*T*Q.P b by
      rw [sub_eq_iff_eq_add,← Matrix.add_mul,← Matrix.add_mul,add_comm,id,Matrix.one_mul]]
    exact loss
  · rename_i e
    rw [Square.Close,sub_zero]
    exact estimate j v b (fun a ha => h a b (by rw [ha]; exact Ne.symm e))

theorem turn {i j : J}
    (u : ∀ a q, sign a i ≠ sign q i → 32*size (P.P a*T*Q.P q) ≤ ε)
    (v : ∀ a q, sign a j ≠ sign q j → 32*size (R.P a*T*Q.P q) ≤ ε)
    (p q : Bool) :
    Square.Close ε (part R j q * part P i p * T) (part P i p * part R j q * T) := by
  have step (b : I) :
      Square.Close (ε/4) (part R j q * part P i p * T * Q.P b)
        (part P i p * part R j q * T * Q.P b) := by
    have a := separate p b u
    have z := separate q b v
    have a' := a.lproj (part_proj R j q)
    have z' := z.lproj (part_proj P i p)
    have pos : 0 ≤ ε := by
      have x := (ThomGame.Analysis.rectHSNorm_nonneg _ _).trans a
      linarith
    simp only [Matrix.mul_assoc]
    split_ifs at a z a' z' <;> try simp only [Matrix.mul_zero] at a' z'
    · exact ((a'.trans z).trans (z'.trans a).symm).mono (by linarith)
    · exact ((a'.trans z).trans z'.symm).mono (by linarith)
    · exact (a'.trans (z'.trans a).symm).mono (by linarith)
    · exact (a'.trans z'.symm).mono (by linarith)
  have r := Square.Close.sum step
  rw [← Matrix.mul_sum,← Matrix.mul_sum,Q.ok.total,Matrix.mul_one,Matrix.mul_one,
    Fintype.card_fin,Nat.cast_ofNat] at r
  exact r.mono (by linarith)

#print axioms turn
end
end MIPStar.Connes.Weft
