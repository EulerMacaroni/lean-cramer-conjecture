module

public import CramerConjecture.TraceBound
import CramerConjecture.PartialSums
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Rank two in dimension four

On the kernel of N² a two-vector estimate bounds the diagonal of P - N.
When N⁴ = 0 the adjoint gives the same estimate on the orthogonal complement.
The trace then gives the sharp lower bound. The upper bound pairs the range
of P with its orthogonal complement and works in every even dimension.
-/

open Module Submodule Real
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace CramerConjecture

variable {n : ℕ}

private theorem half_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]

/-- Orthogonal cancellation for the two test vectors x + Nx and Nx. -/
private theorem two_vector_identity {P N : Space n →L[ℂ] Space n}
    (hP : IsStarProjection P) {x : Space n} (hx : N (N x) = 0) :
    ‖(P - N) (x + N x)‖ ^ 2 + ‖(P - N) (N x)‖ ^ 2 = ‖P x‖ ^ 2 + ‖N x‖ ^ 2 := by
  have orth (v w : Space n) : ⟪P v, w - P w⟫_ℂ = 0 := by
    have hfix : P (P v) = P v := DFunLike.congr_fun hP.isIdempotentElem.eq v
    have he : ⟪P (P v), w⟫_ℂ = ⟪P v, P w⟫_ℂ := hP.isSelfAdjoint.isSymmetric _ _
    rw [inner_sub_right, ← he, hfix, sub_self]
  change ‖P (x + N x) - N (x + N x)‖ ^ 2 + ‖P (N x) - N (N x)‖ ^ 2 = _
  rw [map_add, map_add, hx, add_zero, sub_zero, ← sub_sub_eq_add_sub,
    norm_sub_sq (𝕜 := ℂ), orth, map_zero]
  have h := norm_add_sq (𝕜 := ℂ) (P (N x)) (N x - P (N x))
  rw [add_sub_cancel, orth, map_zero] at h
  linarith

private theorem diagonal_lt_half {P N : Space n →L[ℂ] Space n}
    (hP : IsStarProjection P) (h : ‖P - N‖ < 1 / √2)
    {x : Space n} (hx : ‖x‖ = 1) (hker : N (N x) = 0) :
    (⟪x, (P - N) x⟫_ℂ).re < 1 / 2 := by
  have hpos : 0 < ‖x + N x‖ ^ 2 + ‖N x‖ ^ 2 := by
    by_cases hz : N x = 0
    · simp [hz, hx]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hz) 2)
  have he (z : Space n) : ‖(P - N) z‖ ^ 2 ≤ ‖P - N‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((P - N).le_opNorm z) 2
  have hb := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)) hpos
  rw [half_sq, mul_add] at hb
  have ht := (add_le_add (he (x + N x)) (he (N x))).trans_lt hb
  rw [two_vector_identity hP hker, norm_add_sq (𝕜 := ℂ), hx] at ht
  have hfix : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
  have ha : ⟪P x, P x⟫_ℂ = ⟪x, P (P x)⟫_ℂ := hP.isSelfAdjoint.isSymmetric _ _
  change RCLike.re ⟪x, P x - N x⟫_ℂ < _
  rw [inner_sub_right, map_sub, ← hfix, ← ha, inner_self_eq_norm_sq]
  linarith

private theorem diagonal_lt_half_orthogonal {P N : Space n →L[ℂ] Space n}
    (hP : IsStarProjection P) (h : ‖P - N‖ < 1 / √2) (hN : N ^ 4 = 0)
    {x : Space n} (hx : ‖x‖ = 1) (hx' : x ∈ (LinearMap.ker (N ^ 2).toLinearMap)ᗮ) :
    (⟪x, (P - N) x⟫_ℂ).re < 1 / 2 := by
  have hker : star N (star N x) = 0 := by
    suffices ∀ z, ⟪z, star N (star N x)⟫_ℂ = 0 from inner_self_eq_zero.mp (this _)
    intro z
    change ⟪z, ContinuousLinearMap.adjoint N (ContinuousLinearMap.adjoint N x)⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    apply (mem_orthogonal _ _).mp hx'
    exact DFunLike.congr_fun hN z
  have he : P - star N = ContinuousLinearMap.adjoint (P - N) := by
    rw [map_sub, show ContinuousLinearMap.adjoint P = P from hP.isSelfAdjoint.star_eq]
    rfl
  have hb := diagonal_lt_half hP (N := star N) (by rwa [he, LinearIsometryEquiv.norm_map]) hx hker
  rw [he, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re] at hb
  exact hb

private theorem trace_lt_half {P N : Space n →L[ℂ] Space n}
    (hn : 0 < n) (hP : IsStarProjection P) (h : ‖P - N‖ < 1 / √2) (hN : N ^ 4 = 0) :
    (LinearMap.trace ℂ (Space n) (P - N).toLinearMap).re < n / 2 := by
  let S := LinearMap.ker (N ^ 2).toLinearMap
  let b := ((stdOrthonormalBasis ℂ S).prod (stdOrthonormalBasis ℂ Sᗮ)).map
    S.orthogonalDecomposition.symm
  let ι := Fin (finrank ℂ S) ⊕ Fin (finrank ℂ Sᗮ)
  have hc : Fintype.card ι = n := by
    simp [ι, S.finrank_add_finrank_orthogonal, Space]
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rwa [hc])
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  calc
    _ < ∑ _i : ι, (1 / 2 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have hx : ‖b i‖ = 1 := b.orthonormal.1 i
      have hi : b i ∈ S ∨ b i ∈ Sᗮ := by
        cases i with
        | inl i => left; simp [b, OrthonormalBasis.prod_apply]
        | inr i => right; simp [b, OrthonormalBasis.prod_apply]
      rcases hi with hi | hi
      · exact diagonal_lt_half hP h hx hi
      · exact diagonal_lt_half_orthogonal hP h hN hx hi
    _ = _ := by simp [hc, div_eq_mul_inv]

/-- In any dimension a projection of rank at least half the dimension is at
least 1/√2 from every operator whose fourth power vanishes. -/
public theorem lower_bound_of_pow_four_eq_zero {P N : Mat n} (hn : 0 < n)
    (hP : IsStarProjection P) (hr : n ≤ 2 * P.rank) (hN : N ^ 4 = 0) :
    1 / √2 ≤ ‖P - N‖ := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  by_contra! h
  have hclose : ‖e P - e N‖ < 1 / √2 := by
    rw [← map_sub]
    exact (Matrix.l2_opNorm_toEuclideanCLM _).trans_lt h
  have ht := trace_lt_half hn (hP.map e) hclose (by rw [← map_pow, hN, map_zero])
  rw [← map_sub] at ht
  unfold e at ht
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin n) ℂ).toBasis,
    LinearMap.toMatrix_toLin, Matrix.trace_sub, trace_eq_rank hP,
    (Matrix.isNilpotent_trace_of_isNilpotent (show IsNilpotent N from ⟨4, hN⟩)).eq_zero,
    sub_zero, Complex.natCast_re] at ht
  linarith [show (n : ℝ) ≤ 2 * P.rank by exact_mod_cast hr]

/-- In paired coordinates the witness sends (x,y) to (w,-w), where w = (x+y)/2.
Its error sends (x,y) to ((x-y)/2,(x+y)/2). -/
private theorem paired_approximant (S : Submodule ℂ (Space n)) (U : S ≃ₗᵢ[ℂ] Sᗮ) :
    ∃ N : Space n →L[ℂ] Space n, N ^ 2 = 0 ∧
      ∀ z, ‖(S.starProjection - N) z‖ = 1 / √2 * ‖z‖ := by
  let f : Space n →L[ℂ] S := (1 / 2 : ℂ) • (S.orthogonalProjectionOnto +
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Sᗮ.orthogonalProjectionOnto)
  let g : S →L[ℂ] Space n := S.subtypeL - Sᗮ.subtypeL.comp
    U.toContinuousLinearEquiv.toContinuousLinearMap
  have hf (w : S) : f (g w) = 0 := by
    change (1 / 2 : ℂ) • (S.orthogonalProjectionOnto (↑w - ↑(U w)) +
      U.symm (Sᗮ.orthogonalProjectionOnto (↑w - ↑(U w)))) = 0
    rw [map_sub, map_sub, orthogonalProjectionOnto_mem_subspace_eq_self,
      orthogonalProjectionOnto_apply_of_mem_orthogonal (U w).property,
      orthogonalProjectionOnto_orthogonal_apply_eq_zero w.property,
      orthogonalProjectionOnto_mem_subspace_eq_self]
    simp
  refine ⟨g.comp f, ?_, fun z => ?_⟩
  · apply ContinuousLinearMap.ext
    intro z
    change g (f (g (f z))) = 0
    rw [hf, map_zero]
  let x := S.orthogonalProjectionOnto z
  let y := U.symm (Sᗮ.orthogonalProjectionOnto z)
  let w := (1 / 2 : ℂ) • (x + y)
  have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
    unfold y
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_sq_eq_add_norm_sq_starProjection z S).symm
  have horth : ⟪(↑(x - w) : Space n), ↑(U w)⟫_ℂ = 0 :=
    (S.mem_orthogonal _).mp (U w).property _ (x - w).property
  have hdiff : x - w = (1 / 2 : ℂ) • (x - y) := by unfold w; module
  have hc : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, half_sq]
  change ‖(x : Space n) - ((w : Space n) - ↑(U w))‖ ^ 2 = _
  rw [sub_sub_eq_add_sub, add_sub_right_comm, ← Submodule.coe_sub,
    norm_add_sq (𝕜 := ℂ), horth, map_zero]
  change ‖x - w‖ ^ 2 + 2 * 0 + ‖U w‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, hdiff]
  unfold w
  rw [norm_smul, norm_smul, hc, mul_pow, mul_pow, norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]
  linarith

/-- Every half-rank projection admits a square-zero approximant whose error
scales all Euclidean lengths by 1/√2. -/
public theorem exists_square_zero_of_half_rank {P : Mat n} (hP : IsStarProjection P)
    (hr : 2 * P.rank = n) :
    ∃ N : Mat n, N ^ 2 = 0 ∧ ∀ z : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (P - N) z‖ = 1 / √2 * ‖z‖ := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  let S := LinearMap.range (e P).toLinearMap
  have hdim : finrank ℂ S = finrank ℂ Sᗮ := by
    have h : finrank ℂ S = P.rank := by
      unfold S e
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        ← Matrix.rank_eq_finrank_range_toLin]
    have hsum := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  let U := (stdOrthonormalBasis ℂ S).equiv (stdOrthonormalBasis ℂ Sᗮ) (finCongr hdim)
  obtain ⟨N, hN, hnorm⟩ := paired_approximant S U
  obtain ⟨_, he⟩ := isStarProjection_iff_eq_starProjection_range.mp (hP.map e)
  refine ⟨e.symm N, ?_, fun z => ?_⟩
  · rw [← map_pow, hN, map_zero]
  change ‖e (P - e.symm N) z‖ = _
  rw [map_sub, e.apply_symm_apply, he]
  exact hnorm z

/-- Exact operator-norm distance for a rank-two projection in dimension four. -/
public theorem distance_of_rank_two_four {P : Mat 4} (hP : IsStarProjection P)
    (hr : P.rank = 2) : distance P = 1 / √2 := by
  rw [distance_eq_iff]
  constructor
  · intro N hN
    exact lower_bound_of_pow_four_eq_zero (by decide) hP (by omega)
      ((isNilpotent_iff_pow_eq_zero N).mp hN)
  · obtain ⟨N, hN, hnorm⟩ := exists_square_zero_of_half_rank hP (by omega)
    refine ⟨N, ⟨2, hN⟩, ?_⟩
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => (hnorm z).le

/-- Cramer's formula in the first case outside rank one, corank one and full rank. -/
public theorem distance_eq_value_of_rank_two_four {P : Mat 4} (hP : IsStarProjection P)
    (hr : P.rank = 2) : distance P = value 2 4 := by
  rw [distance_of_rank_two_four hP hr, value]
  norm_num
  rw [show 2 * π / 8 = π / 4 by ring, cos_pi_div_four]
  ring

end CramerConjecture
