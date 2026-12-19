import Connes.Phase3Obstruction.FlintFlat

/-! Integrate the two short commuting estimates exactly. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Oriented (Chart all)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def estimate (a b : ℝ) := 4*(a^2*30+2*a*b*(90/19)+4*a*45+4*111+4*b*9+b^2)

theorem integrate (a b : ℝ) :
    avg (fun n : F => (2*(a*arc n+b+2*n.val))^2) = estimate a b := by
  have m : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
  have u : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
  have f : ∑ i : F, arc i = 90 := by unfold arc;norm_cast
  have g : ∑ i : F, arc i^2 = 570 := by unfold arc;norm_cast
  have h : ∑ i : F, arc i*i.val = 855 := by unfold arc;norm_cast
  have e (i : F) : (2*(a*arc i+b+2*i.val))^2 =
      4*(a^2*arc i^2+(2*a*b)*arc i+4*a*(arc i*i.val)+4*(i.val:ℝ)^2+4*b*i.val+b^2) := by ring
  simp only [Crown.Grid.avg_eq,e,sum_add_distrib,←mul_sum,m,u,f,g,h,sum_const,card_univ,
    show Fintype.card F=19 by decide,nsmul_eq_mul,estimate]
  push_cast
  ring

theorem acrossMean : all flatX ≤ 23500 := by
  have m : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
  have u : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
  have f : ∑ i : F, arc i = 90 := by unfold arc;norm_cast
  have g : ∑ i : F, arc i^2 = 570 := by unfold arc;norm_cast
  have e (j k n : F) : flatX j k n = 2*(arc j*arc n+(k.val+23)+2*n.val) := by unfold flatX;ring
  let a (z : ℝ) := 4*(z^2*30+2*z*32*(90/19)+4*z*45+4*111+4*32*9+1054)
  have b (z : ℝ) : avg (fun k : F => estimate z (k.val+23)) = a z := by
    have t (k : F) : estimate z (k.val+23) =
        (4:ℝ)*(k.val:ℝ)^2+(8*z*(90/19)+328)*k.val+estimate z 23 := by unfold estimate;ring
    simp only [Crown.Grid.avg_eq,t,sum_add_distrib,←mul_sum,m,u,sum_const,card_univ,
      show Fintype.card F=19 by decide,nsmul_eq_mul,a]
    unfold estimate
    push_cast
    ring
  have w (j : F) : a (arc j) = 120*arc j^2+(256*(90/19)+720)*arc j+a 0 := by unfold a;ring
  simp only [all,e,integrate,b,w]
  simp only [Crown.Grid.avg_eq,sum_add_distrib,←mul_sum,f,g,sum_const,card_univ,
    show Fintype.card F=19 by decide,nsmul_eq_mul]
  norm_num [a]

theorem alongMean : all (fun _ => flatY) ≤ 6500 := by
  have m : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
  have u : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
  have e (k n : F) : flatY k n = 2*(0*arc n+(2*k.val+1)+2*n.val) := by unfold flatY;ring
  have t (k : F) : estimate 0 (2*k.val+1) = 16*(k.val:ℝ)^2+304*k.val+estimate 0 1 := by
    unfold estimate
    ring
  apply avg_le
  intro _
  simp only [e,integrate,t]
  simp only [Crown.Grid.avg_eq,sum_add_distrib,←mul_sum,m,u,sum_const,card_univ,
    show Fintype.card F=19 by decide,nsmul_eq_mul]
  norm_num [estimate]

#print axioms acrossMean
#print axioms alongMean
end
end MIPStar.Connes.Phase3Obstruction.Flint
