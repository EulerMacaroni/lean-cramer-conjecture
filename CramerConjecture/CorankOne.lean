module

public import CramerConjecture.Distance
import CramerConjecture.CorankOneLower
import CramerConjecture.CorankOneUpper
import CramerConjecture.TraceBound

/-! # Cramer's distance formula for rank n - 1 -/

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace CramerConjecture

variable {n : ℕ}

private theorem kernel_vector {P : Mat n} (hn : 2 ≤ n) (hP : IsStarProjection P)
    (hr : P.rank = n - 1) :
    ∃ u : Space n, ‖u‖ = 1 ∧ ∀ z,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) P z = z - ⟪u, z⟫_ℂ • u := by
  have hcomp : (1 - P).rank = 1 := by
    have h := trace_eq_rank hP.one_sub
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, trace_eq_rank hP, hr,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_sub_cancel] at h
    exact_mod_cast h.symm
  obtain ⟨u, hu, h⟩ := rank_one_vector hP.one_sub hcomp
  refine ⟨u, hu, fun z => ?_⟩
  rw [← h, map_sub, map_one]
  exact (sub_sub_cancel z _).symm

/-- In corank one the closest distance can be attained with an error that scales
every Euclidean length by Cramer's value. -/
public theorem exists_nilpotent_of_corank_one_projection {P : Mat n} (hn : 2 ≤ n)
    (hP : IsStarProjection P) (hr : P.rank = n - 1) :
    ∃ N : Mat n, IsNilpotent N ∧ ∀ z : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (P - N) z‖ = value (n - 1) n * ‖z‖ := by
  obtain ⟨a⟩ := exists_corank_one_weights hn
  obtain ⟨u, hu, h⟩ := kernel_vector hn hP hr
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  obtain ⟨N, hN, hnorm⟩ := exists_corank_one_approximant a (e P) u hu h
  refine ⟨e.symm N, hN.map e.symm, fun z => ?_⟩
  change ‖e (P - e.symm N) z‖ = _
  rw [map_sub, e.apply_symm_apply, hnorm]

/-- Cramer's Theorem 3.6 (arXiv:1907.09635), for each fixed orthogonal projection. -/
public theorem distance_eq_value_of_corank_one {P : Mat n} (hn : 2 ≤ n)
    (hP : IsStarProjection P) (hr : P.rank = n - 1) : distance P = value (n - 1) n := by
  obtain ⟨a⟩ := exists_corank_one_weights hn
  rw [distance_eq_iff]
  constructor
  · intro N hN
    obtain ⟨u, hu, h⟩ := kernel_vector hn hP hr
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub]
    exact corank_one_lower_bound a (by omega) hu h (hN.map Matrix.toEuclideanCLM)
  · obtain ⟨N, hN, hnorm⟩ := exists_nilpotent_of_corank_one_projection hn hP hr
    refine ⟨N, hN, ?_⟩
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.opNorm_le_bound _ a.pos.le fun z => (hnorm z).le

/-- Every closest nilpotent in corank one has nilpotency index exactly n. -/
public theorem pow_eq_zero_iff_of_closest_corank_one {P N : Mat n} (hn : 2 ≤ n)
    (hP : IsStarProjection P) (hr : P.rank = n - 1) (hN : IsNilpotent N)
    (hmin : ‖P - N‖ = distance P) (k : ℕ) : N ^ k = 0 ↔ n ≤ k := by
  obtain ⟨a⟩ := exists_corank_one_weights hn
  have hclose : ‖P - N‖ < 1 := by
    rw [hmin, distance_eq_value_of_corank_one hn hP hr]
    exact a.lt_one
  constructor
  · intro hk
    have h := rank_pow_bound_of_norm_lt_one hP hclose k
    rwa [hk, Matrix.rank_zero, zero_add, hr, show n - (n - 1) = 1 by omega, mul_one] at h
  · intro hk
    exact pow_eq_zero_of_le hk ((isNilpotent_iff_pow_eq_zero N).mp hN)

end CramerConjecture
