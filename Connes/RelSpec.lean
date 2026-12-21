import Connes.RelKernel

/-! A group-theoretic statement of the precise normalization input.

GYZ arXiv:2610.10248v2, 03-kazhdan-compressor-pair-rezhi.tex lines 103–246.
For each ordered triple (i,j,k) of distinct roots use (A,B,C) = (Xij,Xjk,Xik).
For C the three compatible outer roots in E4 are A, B, C. The mixed action
on C uses precisely A and B as the two factors. -/
namespace MIPStar.ConnesRel
open ConnesCircuit

/-- Root pairs in lexicographic order. -/
inductive Pair where
  | r12 | r13 | r21 | r23 | r31 | r32

variable {G : Type*} [Group G]

end MIPStar.ConnesRel
