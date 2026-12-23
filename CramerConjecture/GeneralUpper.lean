module

public import CramerConjecture.GeneralLower
public import CramerConjecture.FrameSteps

/-! # Attainment and Cramer's conjecture in all ranks

For every nonzero orthogonal projection there is a nilpotent whose error
scales each Euclidean length by the proposed distance. Together with the
determinant lower bound this proves the formula.
-/

open Module Real
open scoped Matrix.Norms.L2Operator

namespace CramerConjecture

variable {n : ℕ}

/-- A scaled isometry as the error of an optimal nilpotent approximant. -/
public theorem exists_nilpotent_of_projection {P : Mat n} (hP : IsStarProjection P)
    (hr : 0 < P.rank) :
    ∃ N : Mat n, IsNilpotent N ∧ ∀ z : Space n,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (P - N) z‖ = value P.rank n * ‖z‖ := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  have hdim : finrank ℂ (LinearMap.range (e P).toLinearMap) = P.rank := by
    unfold e
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      ← Matrix.rank_eq_finrank_range_toLin]
  have hp := hP.map e
  have hmax : P.rank ≤ n := by simpa using P.rank_le_card_width
  rcases hmax.eq_or_lt with he | hl
  · have htop : LinearMap.range (e P).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hdim, he, finrank_euclideanSpace_fin])
    have hfix (z : Space n) : e P z = z := by
      have hz : z ∈ LinearMap.range (e P).toLinearMap := by rw [htop]; trivial
      obtain ⟨x, hx⟩ := hz
      rw [← hx]
      exact DFunLike.congr_fun hp.isIdempotentElem.eq x
    refine ⟨0, IsNilpotent.zero, fun z => ?_⟩
    change ‖e (P - 0) z‖ = _
    rw [sub_zero, hfix, he, value_full_rank (by omega), one_mul]
  · obtain ⟨a, _⟩ := Frame.Ramp.exists_of_rank hr hl
    obtain ⟨N, hN, hnorm⟩ := Frame.complete hp a.dist_pos.le
      (Frame.decompose_projection hp hdim hr hl)
    refine ⟨e.symm N, hN.map e.symm, fun z => ?_⟩
    change ‖e (P - e.symm N) z‖ = _
    rw [map_sub, e.apply_symm_apply, hnorm]

/-- The upper bound, with a witness for each fixed projection. -/
public theorem exists_nilpotent_le_value {P : Mat n} (hP : IsStarProjection P)
    (hr : 0 < P.rank) : ∃ N : Mat n, IsNilpotent N ∧ ‖P - N‖ ≤ value P.rank n := by
  obtain ⟨N, hN, hnorm⟩ := exists_nilpotent_of_projection hP hr
  refine ⟨N, hN, ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hd : 0 ≤ value P.rank n := by
    have hmax : P.rank ≤ n := by simpa using P.rank_le_card_width
    rcases hmax.eq_or_lt with he | hl
    · rw [he, value_full_rank (by omega)]
      exact zero_le_one
    · obtain ⟨a, _⟩ := Frame.Ramp.exists_of_rank hr hl
      exact a.dist_pos.le
  exact ContinuousLinearMap.opNorm_le_bound _ hd fun z => (hnorm z).le

/-- Cramer's Conjecture 5.1, in the fixed-projection formulation. -/
public theorem cramer_conjecture : Statement :=
  statement_iff_upper_bound.mpr fun _ hP hr => exists_nilpotent_le_value hP hr

/-- The distance in Cramer's original secant notation, written using cosine. -/
public theorem distance_eq_cramer_formula {P : Mat n} (hP : IsStarProjection P)
    (hr : 0 < P.rank) :
    distance P = 1 / (2 * cos (π / ((n : ℝ) / P.rank + 2))) := by
  rw [cramer_conjecture P hP hr, value_eq_cramer_formula hr, one_div]

private theorem exists_projection_rank {r : ℕ} (hrn : r ≤ n) :
    ∃ P : Mat n, IsStarProjection P ∧ P.rank = r := by
  let s := Finset.univ.map (Fin.castLEEmb hrn)
  let v (i : Fin n) : ℂ := if i ∈ s then 1 else 0
  let P := Matrix.diagonal v
  have hp : IsStarProjection P := by
    rw [isStarProjection_iff_star_mul_self_eq_self]
    unfold P
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i ∈ s <;> simp [v, h]
  refine ⟨P, hp, ?_⟩
  have h : P.trace = (r : ℂ) := by
    rw [Matrix.trace_diagonal]
    have hcard : s.card = r := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [v, hcard]
  rw [trace_eq_rank hp] at h
  exact_mod_cast h

/-- Cramer's original set-to-set minimum. Both matrices vary, and the bound
is attained for every admissible rank. -/
public theorem cramer_minimum {r : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    IsLeast {x : ℝ | ∃ P N : Mat n, IsStarProjection P ∧ P.rank = r ∧
      IsNilpotent N ∧ x = ‖P - N‖} (1 / (2 * cos (π / ((n : ℝ) / r + 2)))) := by
  constructor
  · obtain ⟨P, hp, he⟩ := exists_projection_rank hrn
    obtain ⟨N, hn, hd⟩ := exists_nearest_nilpotent P
    rw [distance_eq_cramer_formula hp (he.symm ▸ hr), he] at hd
    exact ⟨P, N, hp, he, hn, hd⟩
  · rintro x ⟨P, N, hp, he, hn, rfl⟩
    have h := distance_le P hn
    rwa [distance_eq_cramer_formula hp (he.symm ▸ hr), he] at h

end CramerConjecture
