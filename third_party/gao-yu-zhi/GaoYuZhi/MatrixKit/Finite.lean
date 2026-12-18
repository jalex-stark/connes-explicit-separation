module

public import Support.Finite

/-! Compatibility names for the finite API. The Mathlib proofs are in `Support/Finite.lean`. -/

@[expose] public section
namespace MIPStar.Connes.AltPort

export MIPStar.Connes.MatrixKit (
  exists_finite_median finite_sum_sub_mean finite_sum_sq_sub_mean_le
  exists_finite_class_minimum exists_finite_terminal_path
  finitePairEndpoints finiteMatchingVertices IsFinitePairMatching
  mem_finitePairEndpoints mem_finiteMatchingVertices
  exists_finitePairMatching_cover finitePairMatching_endpoint_weight
  finitePairMatching_fst_injective finitePairMatching_snd_injective
  finiteSign finiteSign_not finiteSign_sq finiteSignFlip finiteSignSum finiteSignSum_map
  finiteSign_expect_mul finiteSignSum_expect_norm_sq
  sqrt_expect_sq_le_of_pointwise
  highRelation_triple_overlap highRelation_low_product_impossible
)
end MIPStar.Connes.AltPort
