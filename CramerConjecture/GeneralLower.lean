module

public import CramerConjecture.DeterminantAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cramer's lower bound in all ranks

At the proposed angle θ the endpoint formula for the sum of arguments is zero.
If all the step norms were smaller than the proposed distance, the sum would
be strictly negative.
-/

open Real Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CramerConjecture

variable {n m : ℕ} {P : Mat n}

private theorem value_angle {r : ℕ} (hr : 0 < r) (hm : 0 < m) :
    ∃ θ : ℝ, 0 < θ ∧ θ < π / 2 ∧ value r m = (2 * cos θ)⁻¹ ∧
      (r : ℝ) * (π - 2 * θ) - m * θ = 0 := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hd : 0 < (m : ℝ) + 2 * r := by positivity
  refine ⟨r * π / (m + 2 * (r : ℝ)), by positivity, ?_, rfl, ?_⟩
  · rw [div_lt_iff₀ hd]
    linarith [mul_pos hm' Real.pi_pos]
  · field_simp
    ring

namespace PositiveChain

open DetAngle

/-- At least one step of a chain of m rank-at-most-one increments has norm
at least the proposed value for rank P and dimension m. -/
public theorem exists_large_step (C : PositiveChain P m) (hP : IsStarProjection P)
    (hr : 0 < P.rank) (hm : 0 < m) (hstep : ∀ k < m, (C.A (k + 1) - C.A k).rank ≤ 1) :
    ∃ k < m, value P.rank m ≤ ‖CFC.sqrt (1 - C.A k) * CFC.sqrt (C.A (k + 1))‖ := by
  obtain ⟨θ, hθ, hθ', hv, he⟩ := value_angle hr hm
  have hc : 0 < 2 * cos θ := mul_pos two_pos
    (cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩)
  by_contra! h
  have him (t : ℝ) (ht : t ∈ Icc θ (π / 2)) (k : ℕ) (hk : k < m) :
      (W t (C.A k) (C.A (k + 1))).im < 0 := by
    apply im_neg (hθ.trans_le ht.1) ht.2 (C.nonneg hk.le)
      ((C.le_end hk.le).trans hP.le_one) (C.nonneg hk) (hstep k hk)
    have hcos := cos_le_cos_of_nonneg_of_le_pi hθ.le
      (ht.2.trans (by linarith [Real.pi_pos])) ht.1
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcos zero_le_two) (norm_nonneg _)) ?_
    have hl := mul_lt_mul_of_pos_left (h k hk) hc
    rwa [hv, mul_inv_cancel₀ hc.ne'] at hl
  have hneg : phaseSum C θ < 0 := Finset.sum_neg
    (fun k hk => Complex.arg_neg_iff.mpr
      (him θ (left_mem_Icc.mpr hθ'.le) k (Finset.mem_range.mp hk)))
    (Finset.nonempty_range_iff.mpr hm.ne')
  rw [phaseSum_eq C hP hθ hθ'.le him, he] at hneg
  exact lt_irrefl _ hneg

end PositiveChain

/-- The lower bound in Cramer's conjecture for every nonzero orthogonal projection. -/
public theorem value_le_distance {P : Mat n} (hP : IsStarProjection P) (hr : 0 < P.rank) :
    value P.rank n ≤ distance P := by
  have hn : 0 < n := by simpa using hr.trans_le P.rank_le_card_width
  exact le_distance_of_chain_bound hP fun C => C.exists_large_step hP hr hn

/-- Only the construction of a matching nilpotent remains for the general formula. -/
public theorem statement_iff_upper_bound :
    Statement ↔ ∀ {n : ℕ} (P : Mat n), IsStarProjection P → 0 < P.rank →
      ∃ N : Mat n, IsNilpotent N ∧ ‖P - N‖ ≤ value P.rank n := by
  constructor
  · intro h n P hP hr
    exact ((distance_eq_iff _ _).mp (h P hP hr)).2
  · intro h n P hP hr
    obtain ⟨N, hN, hn⟩ := h P hP hr
    exact le_antisymm ((distance_le P hN).trans hn) (value_le_distance hP hr)

end CramerConjecture
