module

public import CramerConjecture.Distance
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The trace bound and the full-rank case -/

public section

open scoped Matrix.Norms.L2Operator
open Real

namespace CramerConjecture

variable {n : ℕ}

theorem trace_eq_rank {P : Mat n} (hP : IsStarProjection P) : P.trace = (P.rank : ℂ) := by
  have h : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin ∘ₗ P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, hP.isIdempotentElem.eq]
  rw [← P.trace_mulVecLin_eq, (LinearMap.IsIdempotentElem.isProj_range _ h).trace,
    ← P.finrank_range_mulVecLin]

theorem norm_trace_le (A : Mat n) : ‖A.trace‖ ≤ n * ‖A‖ := by
  calc
    ‖A.trace‖ ≤ ∑ i, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖A‖ := Finset.sum_le_sum fun i _ => A.norm_apply_le_l2_opNorm i i
    _ = n * ‖A‖ := by simp

theorem rank_div_le_distance {P : Mat n} (hP : IsStarProjection P) (hn : 0 < n) :
    (P.rank : ℝ) / n ≤ distance P := by
  obtain ⟨N, hN, hd⟩ := exists_nearest_nilpotent P
  rw [hd, div_le_iff₀ (by positivity : (0 : ℝ) < n), mul_comm]
  have h := norm_trace_le (P - N)
  rw [Matrix.trace_sub, trace_eq_rank hP,
    (Matrix.isNilpotent_trace_of_isNilpotent hN).eq_zero, sub_zero] at h
  simpa using h

theorem distance_le_one {P : Mat n} (hP : IsStarProjection P) : distance P ≤ 1 := by
  refine (distance_le P IsNilpotent.zero).trans ?_
  rw [sub_zero]
  exact hP.norm_le

theorem value_full_rank (hn : 0 < n) : value n n = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have angle : n * π / (n + 2 * (n : ℝ)) = π / 3 := by
    field_simp
    ring
  rw [value, angle, cos_pi_div_three]
  norm_num

theorem distance_eq_value_of_full_rank {P : Mat n} (hP : IsStarProjection P)
    (hr : P.rank = n) (hn : 0 < n) : distance P = value P.rank n := by
  have h := rank_div_le_distance hP hn
  rw [hr, div_self (by positivity : (n : ℝ) ≠ 0)] at h
  rw [hr, value_full_rank hn]
  exact le_antisymm (distance_le_one hP) h

end CramerConjecture
