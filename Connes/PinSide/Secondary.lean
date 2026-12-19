import Connes.PinSide.Distance
import Connes.PinScore.Projection

/-! Together the two secondary failures are exactly one squared distance. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore
open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {A B C T R : H →L[ℂ] H}

theorem orthogonal (hb : Effect B) (bid : B * B = B) (x : H) :
    ‖x‖^2 = ‖B x‖^2 + ‖(1-B) x‖^2 := by
  have beq : B (B x) = B x := DFunLike.congr_fun bid x
  have h : ‖B x‖^2 = dprod x (B x) := by rw [← dprod_self,hb.flip,beq]
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,norm_diff,h]
  ring

theorem together (ha : Effect A) (hb : Effect B) (hc : Effect C)
    (bid : B * B = B) (cid : C * C = C) (ac : Commute A C)
    (bc : Commute B C) (ψ : H) :
    pair (A*B*A) (1-C) ψ + pair (A*(1-B)*A) C ψ =
      ‖B (A ψ) - A (C ψ)‖^2 := by
  rw [cut_event hb ha hc.neg bid (compl_id cid) (compatible bc) (compatible ac),
    cut_event hb.neg ha hc (compl_id bid) cid (compatible' bc) ac,
    orthogonal hb bid (B (A ψ) - A (C ψ))]
  have beq : B (B (A ψ)) = B (A ψ) := DFunLike.congr_fun bid _
  have h : (1-B) (B (A ψ)) = 0 := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,beq,sub_self]
  rw [ContinuousLinearMap.sub_apply (1 : H →L[ℂ] H) C,ContinuousLinearMap.one_apply,
    map_sub A,map_sub B,map_sub B,map_sub (1-B),beq,h,zero_sub,norm_neg]

#print axioms orthogonal
#print axioms together
end MIPStar.Connes.PinSide
