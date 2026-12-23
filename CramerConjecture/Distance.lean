module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp

/-! # The operator-norm distance from a complex matrix to the nilpotent cone -/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Real

namespace CramerConjecture

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- Distance in the operator norm induced by the Euclidean norm on ℂⁿ. -/
noncomputable def distance (A : Mat n) : ℝ :=
  Metric.infDist A {N | IsNilpotent N}

/-- Cramer's value in rank r and dimension n, in the equivalent form of Izumi and Mori. -/
noncomputable def value (r n : ℕ) : ℝ :=
  (2 * cos (r * π / (n + 2 * (r : ℝ))))⁻¹

/-- The fixed-projection form of Cramer's Conjecture 5.1. -/
def Statement : Prop :=
  ∀ {n : ℕ} (P : Mat n), IsStarProjection P → 0 < P.rank → distance P = value P.rank n

theorem value_eq_cramer_formula {r : ℕ} (hr : 0 < r) (n : ℕ) :
    value r n = (2 * cos (π / ((n : ℝ) / r + 2)))⁻¹ := by
  have angle : r * π / (n + 2 * (r : ℝ)) = π / ((n : ℝ) / r + 2) := by
    field_simp
  rw [value, angle]

theorem isNilpotent_iff_pow_eq_zero (N : Mat n) : IsNilpotent N ↔ N ^ n = 0 := by
  refine ⟨fun hN => ?_, fun h => ⟨n, h⟩⟩
  have hchar := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
  simpa only [hchar, Fintype.card_fin, Polynomial.aeval_X_pow] using N.aeval_self_charpoly

theorem isClosed_nilpotents (n : ℕ) : IsClosed {N : Mat n | IsNilpotent N} := by
  simp_rw [isNilpotent_iff_pow_eq_zero]
  exact isClosed_eq (continuous_id.pow n) continuous_const

theorem exists_nearest_nilpotent (A : Mat n) :
    ∃ N : Mat n, IsNilpotent N ∧ distance A = ‖A - N‖ := by
  simpa only [distance, Set.mem_ofPred_eq, dist_eq_norm] using
    (isClosed_nilpotents n).exists_infDist_eq_dist ⟨0, IsNilpotent.zero⟩ A

theorem distance_le (A : Mat n) {N : Mat n} (hN : IsNilpotent N) :
    distance A ≤ ‖A - N‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (s := {N | IsNilpotent N}) hN

/-- Split exact distance into a universal lower bound and a matching witness. -/
theorem distance_eq_iff (A : Mat n) (d : ℝ) :
    distance A = d ↔
      (∀ N : Mat n, IsNilpotent N → d ≤ ‖A - N‖) ∧
      ∃ N : Mat n, IsNilpotent N ∧ ‖A - N‖ ≤ d := by
  obtain ⟨M, hM, hm⟩ := exists_nearest_nilpotent A
  constructor
  · rintro rfl
    exact ⟨fun _ hN => distance_le A hN, M, hM, hm.ge⟩
  · rintro ⟨hlower, N, hN, hupper⟩
    exact le_antisymm ((distance_le A hN).trans hupper) ((hlower M hM).trans hm.ge)

end CramerConjecture
