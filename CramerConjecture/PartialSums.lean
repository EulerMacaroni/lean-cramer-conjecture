module

public import CramerConjecture.Distance
import Mathlib.Tactic.Ring

/-! # Partial sums adapted to a unit vector and their Gram matrices -/

@[expose] public section

open Real Module
open scoped InnerProductSpace

namespace CramerConjecture

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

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

/-- Represent a rank-one matrix projection by a unit vector in Euclidean space. -/
theorem rank_one_vector {P : Mat n} (hP : IsStarProjection P) (hr : P.rank = 1) :
    ∃ u : Space n, ‖u‖ = 1 ∧ ∀ z,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) P z = ⟪u, z⟫_ℂ • u := by
  apply projection_vector (hP.map Matrix.toEuclideanCLM)
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin, hr]

/-- Rotate the partial sums so that the last one is the prescribed unit vector. -/
theorem adapted_basis {s : ℕ → ℝ} (hzero : s 0 = 0) (hlast : s n = 1)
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
theorem norm_eq_of_gram (b : Basis (Fin n) ℂ (Space n))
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

/-- A map that lowers a basis after subtracting multiples of predecessor vectors is nilpotent. -/
theorem nilpotent_of_difference_basis (x : ℕ → Space n) (hz : x 0 = 0)
    (b : Basis (Fin n) ℂ (Space n)) (hb : ∀ i, b i = x (i.val + 1))
    (N : Space n →L[ℂ] Space n) (t c : ℕ → ℂ)
    (hN : ∀ i : Fin n, N (x (i.val + 1) - t i.val • x i.val) = c i.val • x i.val) :
    IsNilpotent N := by
  have kill (k : ℕ) (hk : k ≤ n) : (N ^ k) (x k) = 0 := by
    induction k with
    | zero => rw [hz, map_zero]
    | succ k ih =>
      have h : N (x (k + 1)) = c k • x k + t k • N (x k) := by
        apply sub_eq_iff_eq_add.mp
        rw [← map_smul, ← map_sub]
        exact hN ⟨k, hk⟩
      have hprev := ih (by omega)
      have hcomm : (N ^ k) (N (x k)) = N ((N ^ k) (x k)) :=
        DFunLike.congr_fun (pow_succ N k |>.symm.trans (pow_succ' N k)) (x k)
      rw [pow_succ]
      change (N ^ k) (N (x (k + 1))) = 0
      rw [h, map_add, map_smul, map_smul, hcomm, hprev, map_zero, smul_zero, smul_zero, add_zero]
  refine ⟨n, ContinuousLinearMap.ext fun z => ?_⟩
  have hkill (i : Fin n) : (N ^ n) (b i) = 0 := by
    have hi : i.val + 1 ≤ n := i.isLt
    have hsplit : N ^ n = N ^ (n - (i.val + 1)) * N ^ (i.val + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [hb, hsplit]
    change (N ^ (n - (i.val + 1))) ((N ^ (i.val + 1)) (x (i.val + 1))) = 0
    rw [kill _ hi, map_zero]
  change (N ^ n) z = 0
  rw [← b.sum_repr z]
  simp only [map_sum, map_smul, hkill, smul_zero, Finset.sum_const_zero]

end CramerConjecture
