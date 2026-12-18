module

public import Connes.ClipHalf

@[expose] public section
/-! CLIP §2. Inside a projection a smaller projection and its
relative complement give the two non-null answers. -/
namespace MIPStar.Connes.Clip

open Square ThomGame.Analysis Trit Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {G P : M d}

def splitList (G P : M d) : I → M d := ![G,P-G,1-P,0]

theorem split_pvm (g : IsStarProjection G) (p : IsStarProjection P) (e : G ≤ P) :
    Dilate.PVM (splitList G P) := by
  have a := (IsStarProjection.le_iff_mul_eq_left g p).mp e
  have b := (IsStarProjection.le_iff_mul_eq_right g p).mp e
  have f (i : I) : IsStarProjection (splitList G P i) := by
    fin_cases i
    · exact g
    · exact g.sub_of_mul_eq_left p a
    · exact p.one_sub
    · exact ⟨zero_mul _,star_zero _⟩
  refine ⟨fun i => (f i).isSelfAdjoint.isHermitian.eq,fun i => (f i).isIdempotentElem.eq,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | skip
    all_goals
      simp [splitList,sub_mul,mul_sub,a,b,p.isIdempotentElem.eq,g.isIdempotentElem.eq]
  · rw [Fin.sum_univ_four]
    change G+(P-G)+(1-P)+0 = 1
    abel

def trit (g : IsStarProjection G) (p : IsStarProjection P) (e : G ≤ P) : Obs d :=
  ⟨_,split_pvm g p e⟩

theorem trit_act (g : IsStarProjection G) (p : IsStarProjection P) (e : G ≤ P) :
    active (trit g p e) = P := add_sub_cancel _ _

theorem trit_zero (g : IsStarProjection G) (p : IsStarProjection P) (e : G ≤ P) :
    face (trit g p e) 0 = G := rfl

theorem trit_one (g : IsStarProjection G) (p : IsStarProjection P) (e : G ≤ P) :
    face (trit g p e) 1 = (1-G)*P := by
  change P-G = _
  rw [sub_mul,one_mul,(IsStarProjection.le_iff_mul_eq_left g p).mp e]

#print axioms trit

end
end MIPStar.Connes.Clip
