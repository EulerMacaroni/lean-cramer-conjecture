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

/-- At the proposed value, no step of the chain can have slack. For t > θ
all arguments are negative. Their sum tends to zero as t decreases to θ,
so any step still in the open lower half-plane at θ would give a contradiction. -/
public theorem step_norm_eq_of_le (C : PositiveChain P m) (hP : IsStarProjection P)
    (hr : 0 < P.rank) (hstep : ∀ k < m, (C.A (k + 1) - C.A k).rank ≤ 1)
    (hle : ∀ k < m, ‖CFC.sqrt (1 - C.A k) * CFC.sqrt (C.A (k + 1))‖ ≤ value P.rank m)
    {j : ℕ} (hj : j < m) :
    ‖CFC.sqrt (1 - C.A j) * CFC.sqrt (C.A (j + 1))‖ = value P.rank m := by
  refine le_antisymm (hle j hj) ?_
  by_contra! h
  obtain ⟨θ, hθ, hθ', hv, he⟩ := value_angle hr (Nat.zero_le j |>.trans_lt hj)
  have hc : 0 < 2 * cos θ := mul_pos two_pos
    (cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩)
  have hneg : (W θ (C.A j) (C.A (j + 1))).im < 0 := by
    apply im_neg hθ hθ'.le (C.nonneg hj.le) ((C.le_end hj.le).trans hP.le_one)
      (C.nonneg hj) (hstep j hj)
    have hl := mul_lt_mul_of_pos_left h hc
    rwa [hv, mul_inv_cancel₀ hc.ne'] at hl
  have him (t : ℝ) (ht : t ∈ Ioc θ (π / 2)) (k : ℕ) (hk : k < m) :
      (W t (C.A k) (C.A (k + 1))).im < 0 := by
    apply im_neg (hθ.trans ht.1) ht.2 (C.nonneg hk.le)
      ((C.le_end hk.le).trans hP.le_one) (C.nonneg hk) (hstep k hk)
    have ht0 := cos_nonneg_of_mem_Icc
      (show t ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
    have hcos := cos_lt_cos_of_nonneg_of_le_pi hθ.le
      (ht.2.trans (by linarith [Real.pi_pos])) ht.1
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle k hk) (by positivity)) ?_
    rw [hv]
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcos two_pos)
      (inv_pos.mpr hc)).trans_eq (mul_inv_cancel₀ hc.ne')
  let f (t : ℝ) := (P.rank : ℝ) * (π - 2 * t) - m * t
  let g (k : ℕ) (t : ℝ) := (W t (C.A k) (C.A (k + 1))).arg
  have hcomp (t : ℝ) (ht : t ∈ Ioc θ (π / 2)) : f t ≤ g j t := by
    have hs := phaseSum_eq C hP (hθ.trans ht.1) ht.2 fun u hu =>
      him u ⟨ht.1.trans_le hu.1, hu.2⟩
    change (∑ k ∈ Finset.range m, g k t) = f t at hs
    rw [← hs, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)]
    apply add_le_of_nonpos_right
    exact Finset.sum_nonpos fun k hk => (Complex.arg_neg_iff.mpr
      (him t ht k (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)))).le
  have hmem : θ ∈ closure (Ioc θ (π / 2)) := by
    rw [closure_Ioc hθ'.ne]
    exact left_mem_Icc.mpr hθ'.le
  have hg : ContinuousAt (g j) θ :=
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inr hneg.ne))).comp
      (f := fun t => W t (C.A j) (C.A (j + 1))) (continuous_W _ _).continuousAt
  have hf : Continuous f := by unfold f; fun_prop
  have hlim := ContinuousWithinAt.closure_le hmem hf.continuousWithinAt hg.continuousWithinAt hcomp
  exact (Complex.arg_neg_iff.mpr hneg).not_ge (he ▸ hlim : 0 ≤ g j θ)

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

/-- For any nilpotent attaining the proposed bound, every corner along
every compatible complete flag attains that same norm. -/
public theorem ProjectionFlag.corner_eq_of_optimal {N : Mat n} {F : ProjectionFlag n n}
    (hF : F.Lowers N) (hd : ∀ k ≤ n, (F.E k).rank = k)
    (hP : IsStarProjection P) (hr : 0 < P.rank) (h : ‖P - N‖ ≤ value P.rank n)
    {j : ℕ} (hj : j < n) :
    ‖(1 - F.E j) * P * F.E (j + 1)‖ = value P.rank n := by
  rw [F.corner_norm_eq hP.nonneg, PositiveChain.norm_step_eq _ hP hj]
  apply PositiveChain.step_norm_eq_of_le _ hP hr _ _ hj
  · intro k hk
    have he := F.rank_step hk
    rw [hd _ hk.le, hd _ hk] at he
    exact (F.rank_compress_sub_le hP.nonneg k).trans (by omega)
  · intro k hk
    rw [← PositiveChain.norm_step_eq _ hP hk, ← F.corner_norm_eq hP.nonneg]
    exact (hF.corner_le P hk).trans h

end CramerConjecture
