module

public import CramerConjecture.RankOneBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MacDonald's rank-one theorem

Choose a unit vector u spanning the range of P and a basis of partial sums
x₁, …, xₙ = u with ⟪xᵢ, xⱼ⟫ = sᵢ for i ≤ j. The weights sᵢ come from
the lower bound. Set x₀ = 0 and N xᵢ = sᵢ xᵢ₋₁. The recurrence for the
weights gives ⟪(P - N)xᵢ, (P - N)xⱼ⟫ = d² ⟪xᵢ, xⱼ⟫, where d = value 1 n.
-/

open Real Module
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace CramerConjecture

private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

private noncomputable def prefixVector (n : ℕ) (s : ℕ → ℝ) (k : ℕ) : Space n :=
  WithLp.toLp 2 fun i : Fin n => if i.val < k then (√(s (i.val + 1) - s i.val) : ℂ) else 0

private theorem prefix_zero (n : ℕ) (s : ℕ → ℝ) : prefixVector n s 0 = 0 := by
  ext
  simp [prefixVector]

private theorem prefix_succ (s : ℕ → ℝ) (i : Fin n) :
    prefixVector n s (i.val + 1) = prefixVector n s i.val +
      (√(s (i.val + 1) - s i.val) : ℂ) • EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [prefixVector]
  · have hval : j.val ≠ i.val := fun he => h (Fin.ext he)
    simp [prefixVector, h, le_iff_lt_or_eq, hval]

private theorem inner_prefix {s : ℕ → ℝ} (hzero : s 0 = 0)
    (hinc : ∀ k < n, s k < s (k + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ⟪prefixVector n s i, prefixVector n s j⟫_ℂ = (s i : ℂ) := by
  induction i with
  | zero =>
    rw [prefix_zero, inner_zero_left, hzero, Complex.ofReal_zero]
  | succ i ih =>
    have hi : i < n := by omega
    rw [prefix_succ s ⟨i, hi⟩, inner_add_left, ih (by omega), inner_smul_left,
      EuclideanSpace.inner_single_left]
    change (s i : ℂ) + _ * (_ * if i < j then (√(s (i + 1) - s i) : ℂ) else 0) = _
    rw [ite_eq_left (show i < j from hij), map_one, one_mul, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (hinc i hi).le)]
    simp

private theorem prefix_basis {s : ℕ → ℝ} (hinc : ∀ k < n, s k < s (k + 1)) :
    ∃ b : Basis (Fin n) ℂ (Space n), ∀ i, b i = prefixVector n s (i.val + 1) := by
  let f (i : Fin n) := prefixVector n s (i.val + 1)
  let S := Submodule.span ℂ (Set.range f)
  have hmem (k : ℕ) (hk : k ≤ n) : prefixVector n s k ∈ S := by
    cases k with
    | zero =>
      rw [prefix_zero]
      exact S.zero_mem
    | succ k => exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  have hspan : ⊤ ≤ S := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change EuclideanSpace.basisFun (Fin n) ℂ i ∈ S
    rw [EuclideanSpace.basisFun_apply]
    have hpos := sub_pos.mpr (hinc i.val i.isLt)
    have hne : (√(s (i.val + 1) - s i.val) : ℂ) ≠ 0 := by positivity
    have hd := S.sub_mem (hmem (i.val + 1) i.isLt) (hmem i.val i.isLt.le)
    rw [prefix_succ s i, add_sub_cancel_left] at hd
    exact (S.smul_mem_iff hne).mp hd
  refine ⟨basisOfTopLeSpanOfCardEqFinrank f hspan (by simp [Space]), ?_⟩
  intro i
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

private theorem unitary_between {u v : Space n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : Space n ≃ₗᵢ[ℂ] Space n, U u = v := by
  let f := LinearIsometry.toSpanSingleton ℂ (Space n) hu
  let g := LinearIsometry.toSpanSingleton ℂ (Space n) hv
  let L := g.comp f.equivRange.symm.toLinearIsometry
  have hsurj := LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective
  refine ⟨LinearIsometryEquiv.ofSurjective L.extend hsurj, ?_⟩
  have h := L.extend_apply (f.equivRange 1)
  change L.extend (f 1) = g (f.equivRange.symm (f.equivRange 1)) at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  change L.extend u = v
  simpa [f, g] using h

private theorem projection_vector {P : Space n →L[ℂ] Space n} (hP : IsStarProjection P)
    (hr : finrank ℂ (LinearMap.range P.toLinearMap) = 1) :
    ∃ u : Space n, ‖u‖ = 1 ∧ ∀ x, P x = ⟪u, x⟫_ℂ • u := by
  let S := LinearMap.range P.toLinearMap
  have hS : S ≠ ⊥ := by
    intro h
    change finrank ℂ S = 1 at hr
    rw [h, finrank_bot] at hr
    contradiction
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  let u := (‖v‖⁻¹ : ℂ) • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv0
  have huS : u ∈ S := S.smul_mem _ hv
  have hfix : P u = u := by
    obtain ⟨x, hx⟩ := huS
    change P x = u at hx
    rw [← hx]
    exact DFunLike.congr_fun hP.isIdempotentElem.eq x
  refine ⟨u, hu, fun x => ?_⟩
  have hx : P x ∈ S := ⟨x, rfl⟩
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hspan : S = ℂ ∙ u := eq_span_singleton_of_mem_of_finrank_eq_one hr huS hne
  rw [hspan] at hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  have hi : ⟪u, x⟫_ℂ = ⟪u, P x⟫_ℂ :=
    (congrArg (fun v => ⟪v, x⟫_ℂ) hfix.symm).trans (hP.isSelfAdjoint.isSymmetric u x)
  rw [hi, ← hc, inner_smul_right, inner_self_eq_one_of_norm_eq_one hu, mul_one]

/-- Rotate the partial sums so that the last one is the prescribed unit vector. -/
private theorem adapted_basis {s : ℕ → ℝ} (hzero : s 0 = 0) (hlast : s n = 1)
    (hinc : ∀ k < n, s k < s (k + 1)) {u : Space n} (hu : ‖u‖ = 1) :
    ∃ (x : ℕ → Space n) (b : Basis (Fin n) ℂ (Space n)),
      x 0 = 0 ∧ x n = u ∧ (∀ i, b i = x (i.val + 1)) ∧
      ∀ i j, i ≤ j → j ≤ n → ⟪x i, x j⟫_ℂ = (s i : ℂ) := by
  have hnorm : ‖prefixVector n s n‖ = 1 := by
    have h := inner_prefix hzero hinc (le_refl n) (le_refl n)
    rw [inner_self_eq_norm_sq_to_K, hlast] at h
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact h
  obtain ⟨U, hU⟩ := unitary_between hnorm hu
  obtain ⟨b, hb⟩ := prefix_basis hinc
  refine ⟨fun k => U (prefixVector n s k), b.map U.toLinearEquiv, ?_, hU, ?_, ?_⟩
  · simp only [prefix_zero, map_zero]
  · intro i
    simp [hb]
  · intro i j hij hj
    rw [U.inner_map_map, inner_prefix hzero hinc hij hj]

/-- The Gram identity on a basis extends to every vector by sesquilinearity. -/
private theorem norm_eq_of_gram (b : Basis (Fin n) ℂ (Space n))
    (A : Space n →L[ℂ] Space n) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i j, i ≤ j → ⟪A (b i), A (b j)⟫_ℂ = (d : ℂ) ^ 2 * ⟪b i, b j⟫_ℂ) :
    ∀ z, ‖A z‖ = d * ‖z‖ := by
  have hgram (i j : Fin n) : ⟪A (b i), A (b j)⟫_ℂ = (d : ℂ) ^ 2 * ⟪b i, b j⟫_ℂ := by
    rcases le_total i j with hij | hji
    · exact h i j hij
    simpa only [inner_conj_symm, map_mul, map_pow, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) (h j i hji)
  intro z
  have hinner : ⟪A z, A z⟫_ℂ = (d : ℂ) ^ 2 * ⟪z, z⟫_ℂ := by
    rw [← b.sum_repr z]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      hgram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  exact hinner

private theorem nilpotent_of_shift (x : ℕ → Space n) (hx : x 0 = 0)
    (b : Basis (Fin n) ℂ (Space n)) (hb : ∀ i, b i = x (i.val + 1))
    (s : ℕ → ℝ) (N : Space n →L[ℂ] Space n)
    (hN : ∀ i : Fin n, N (b i) = (s (i.val + 1) : ℂ) • x i.val) :
    IsNilpotent N := by
  have hpow (k : ℕ) (hk : k ≤ n) : (N ^ k) (x k) = 0 := by
    induction k with
    | zero => rw [hx, map_zero]
    | succ k ih =>
      rw [pow_succ]
      change (N ^ k) (N (x (k + 1))) = 0
      rw [← hb ⟨k, hk⟩, hN, map_smul, ih (by omega), smul_zero]
  refine ⟨n, ContinuousLinearMap.ext fun z => ?_⟩
  have hkill (i : Fin n) : (N ^ n) (b i) = 0 := by
    have hi : i.val + 1 ≤ n := i.isLt
    have hsplit : N ^ n = N ^ (n - (i.val + 1)) * N ^ (i.val + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [hb, hsplit]
    change (N ^ (n - (i.val + 1))) ((N ^ (i.val + 1)) (x (i.val + 1))) = 0
    rw [hpow _ hi, map_zero]
  change (N ^ n) z = 0
  rw [← b.sum_repr z]
  simp only [map_sum, map_smul, hkill, smul_zero, Finset.sum_const_zero]

private theorem exists_rank_one_approximant (hn : 0 < n) (P : Space n →L[ℂ] Space n)
    (hP : IsStarProjection P) (hr : finrank ℂ (LinearMap.range P.toLinearMap) = 1) :
    ∃ N : Space n →L[ℂ] Space n, IsNilpotent N ∧
      ∀ z, ‖(P - N) z‖ = value 1 n * ‖z‖ := by
  obtain ⟨s, hzero, hlast, hstep⟩ := exists_rank_one_weights hn
  obtain ⟨u, hu, hproj⟩ := projection_vector hP hr
  obtain ⟨x, b, hx, hend, hb, hip⟩ :=
    adapted_basis hzero hlast (fun k hk => (hstep k hk).2.2.1) hu
  let N := (b.constr ℂ fun i => (s (i.val + 1) : ℂ) • x i.val).toContinuousLinearMap
  have hN (i : Fin n) : N (b i) = (s (i.val + 1) : ℂ) • x i.val := by
    simp [N]
  refine ⟨N, nilpotent_of_shift x hx b hb s N hN, ?_⟩
  have hleft (k : ℕ) (hk : k ≤ n) : ⟪x k, u⟫_ℂ = (s k : ℂ) := by
    rw [← hend, hip k n hk le_rfl]
  have hright (k : ℕ) (hk : k ≤ n) : ⟪u, x k⟫_ℂ = (s k : ℂ) := by
    rw [← inner_conj_symm, hleft k hk, Complex.conj_ofReal]
  have hdiff (i : Fin n) :
      (P - N) (b i) = (s (i.val + 1) : ℂ) • (u - x i.val) := by
    change P (b i) - N (b i) = _
    rw [hN, hproj, hb, hright _ i.isLt, smul_sub]
  apply norm_eq_of_gram b _ (by linarith [half_lt_value_one hn])
  intro i j hij
  have htail : ⟪u - x i.val, u - x j.val⟫_ℂ = 1 - (s j.val : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_one_of_norm_eq_one hu,
      hright _ j.isLt.le, hleft _ i.isLt.le, hip _ _ hij j.isLt.le, sub_self, sub_zero]
  have heq : (1 - (s j.val : ℂ)) * s (j.val + 1) = (value 1 n : ℂ) ^ 2 := by
    exact_mod_cast (hstep j.val j.isLt).2.2.2
  rw [hdiff, hdiff, inner_smul_left, inner_smul_right, Complex.conj_ofReal, htail,
    hb, hb, hip _ _ (Nat.succ_le_succ hij) j.isLt, ← heq]
  ring

/-- For a rank-one projection there is a nilpotent whose error scales every Euclidean
length by the same factor. -/
public theorem exists_nilpotent_of_rank_one_projection {P : Mat n} (hP : IsStarProjection P)
    (hr : P.rank = 1) :
    ∃ N : Mat n, IsNilpotent N ∧ ∀ z : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (P - N) z‖ = value 1 n * ‖z‖ := by
  have hpos : 0 < P.rank := by omega
  have hn : 0 < n := by simpa using hpos.trans_le P.rank_le_card_width
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  have hr' : finrank ℂ (LinearMap.range (e P).toLinearMap) = 1 := by
    unfold e
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      ← Matrix.rank_eq_finrank_range_toLin, hr]
  obtain ⟨N, hN, hnorm⟩ := exists_rank_one_approximant hn (e P) (hP.map e) hr'
  refine ⟨e.symm N, hN.map e.symm, fun z => ?_⟩
  change ‖e (P - e.symm N) z‖ = _
  rw [map_sub, e.apply_symm_apply, hnorm]

/-- MacDonald's rank-one distance formula (1995, Theorem 1). -/
public theorem distance_eq_value_of_rank_one {P : Mat n} (hP : IsStarProjection P)
    (hr : P.rank = 1) : distance P = value 1 n := by
  obtain ⟨N, hN, hnorm⟩ := exists_nilpotent_of_rank_one_projection hP hr
  have hpos : 0 < P.rank := by omega
  have hn : 0 < n := by simpa using hpos.trans_le P.rank_le_card_width
  refine le_antisymm ((distance_le P hN).trans ?_) (value_one_le_distance hP hpos)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ (by linarith [half_lt_value_one hn])
    fun z => (hnorm z).le

/-- Rank one minimizes the distance among nonzero orthogonal projections. -/
public theorem rank_one_minimizes {P Q : Mat n} (hP : IsStarProjection P) (hr : P.rank = 1)
    (hQ : IsStarProjection Q) (hq : 0 < Q.rank) : distance P ≤ distance Q := by
  rw [distance_eq_value_of_rank_one hP hr]
  exact value_one_le_distance hQ hq

end CramerConjecture
