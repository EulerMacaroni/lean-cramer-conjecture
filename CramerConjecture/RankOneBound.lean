module

public import CramerConjecture.Distance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rank-one lower bound

We prove the projection case of Mori's Theorem 4 (arXiv:2307.04463) by
bounding the squared norm of the projection on successive kernels of powers
of a nilpotent. The scalar bounds interpolate between zero and one.
-/

public section

open Real
open scoped Matrix.Norms.L2Operator

namespace CramerConjecture

theorem half_lt_value_one {n : ℕ} (hn : 0 < n) : 1 / 2 < value 1 n := by
  have hθ : 0 < π / (n + 2 : ℝ) := by positivity
  have hlt : π / (n + 2 : ℝ) < π / 2 := by
    exact div_lt_div_of_pos_left pi_pos (by norm_num) (by simpa using hn)
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have hc' := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hlt.le hθ
  rw [cos_zero] at hc'
  simp only [value, Nat.cast_one, mul_one, one_mul]
  rw [← one_div (2 * cos _)]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The partial squared lengths shared by the two bounds in rank one. -/
theorem exists_rank_one_weights {n : ℕ} (hn : 0 < n) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧ s n = 1 ∧
      ∀ k < n, 0 ≤ s k ∧ s k < 1 ∧ s k < s (k + 1) ∧ (1 - s k) * s (k + 1) = value 1 n ^ 2 := by
  let θ := π / (n + 2 : ℝ)
  have hθ : 0 < θ := by unfold θ; positivity
  have hπ : ((n : ℝ) + 2) * θ = π := by
    unfold θ
    field_simp
  have hn' : (0 : ℝ) < n := by positivity
  have hc : 0 < cos θ :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by nlinarith⟩
  let u (k : ℕ) := sin (k * θ)
  have hu (k : ℕ) (hk : 0 < k) (hkn : k ≤ n + 1) : 0 < u k := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← hπ]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hkn) hθ
  have step (k : ℕ) : u (k + 2) + u k = 2 * cos θ * u (k + 1) := by
    unfold u
    push_cast
    rw [sin_add_sin, show (((k : ℝ) + 2) * θ + k * θ) / 2 = (k + 1) * θ by ring,
      show (((k : ℝ) + 2) * θ - k * θ) / 2 = θ by ring]
    ring
  let s (k : ℕ) := u k / (2 * cos θ * u (k + 1))
  refine ⟨s, by simp [s, u], ?_, ?_⟩
  · have hzero : u (n + 2) = 0 := by simp [u, hπ]
    have hlast := step n
    rw [hzero, zero_add] at hlast
    have := hu (n + 1) (by omega) le_rfl
    exact (div_eq_one_iff_eq (by positivity)).2 hlast
  · intro k hk
    have hnext := hu (k + 1) (by omega) (by omega)
    have hsucc := hu (k + 2) (by omega) (by omega)
    have hnonneg : 0 ≤ u k := by
      by_cases h : k = 0
      · simp [h, u]
      exact (hu k (by omega) (by omega)).le
    have hdiff : 1 - s k = u (k + 2) / (2 * cos θ * u (k + 1)) := by
      unfold s
      rw [one_sub_div (by positivity), show 2 * cos θ * u (k + 1) - u k = u (k + 2) by
        linarith [step k]]
    have hlt : s k < 1 := by
      rw [← sub_pos, hdiff]
      positivity
    have heq : (1 - s k) * s (k + 1) = value 1 n ^ 2 := by
      rw [hdiff, show value 1 n = (2 * cos θ)⁻¹ by simp [value, θ]]
      change _ * (u (k + 1) / (2 * cos θ * u (k + 2))) = _
      field_simp
    refine ⟨div_nonneg hnonneg (by positivity), hlt, ?_, heq⟩
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hlt.le)
    rw [heq]
    nlinarith only [half_lt_value_one hn, sq_nonneg (s k - 1 / 2)]

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P N : E →L[ℂ] E}

/-- If P is small on y, then y cannot be too close to a vector in the range of P. -/
private theorem projection_separation (hP : IsStarProjection P) (x y : E)
    {s : ℝ} (hs : 0 ≤ s) (hy : ‖P y‖ ^ 2 ≤ s * ‖y‖ ^ 2) :
    (1 - s) * ‖P x‖ ^ 2 ≤ ‖P x - y‖ ^ 2 := by
  have hbound : ‖P y‖ ≤ √s * ‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, sq_sqrt hs]
  have hinner : inner ℂ (P x) y = inner ℂ (P x) (P y) := by
    have hfix : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
    exact (congrArg (fun v => inner ℂ v y) hfix.symm).trans (hP.isSelfAdjoint.isSymmetric (P x) y)
  have hcross := (re_inner_le_norm (𝕜 := ℂ) (P x) (P y)).trans
    (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))
  have hsquare := sq_nonneg (√s * ‖P x‖ - ‖y‖)
  rw [sub_sq, mul_pow, sq_sqrt hs] at hsquare
  rw [norm_sub_sq (𝕜 := ℂ), hinner]
  linarith

private theorem lower_bound_of_pow_eq_zero {n : ℕ} (hn : 0 < n)
    (hP : IsStarProjection P) (hne : P ≠ 0) (hN : N ^ n = 0) :
    value 1 n ≤ ‖P - N‖ := by
  by_contra! hsmall
  obtain ⟨s, _, hlast, hstep⟩ := exists_rank_one_weights hn
  -- N sends the kernel of N^(k+1) into the kernel of N^k.
  have kernel (k : ℕ) (hk : k ≤ n) (x : E) (hx : (N ^ k) x = 0) (hx' : x ≠ 0) :
      ‖P x‖ ^ 2 < s k * ‖x‖ ^ 2 := by
    induction k generalizing x with
    | zero =>
      rw [pow_zero] at hx
      exact (hx' hx).elim
    | succ k ih =>
      obtain ⟨hs, hlt, _, heq⟩ := hstep k hk
      have hprev : ‖P (N x)‖ ^ 2 ≤ s k * ‖N x‖ ^ 2 := by
        by_cases hz : N x = 0
        · simp [hz]
        rw [pow_succ] at hx
        exact (ih (by omega) (N x) hx hz).le
      have hop : ‖P x - N x‖ < value 1 n * ‖x‖ :=
        ((P - N).le_opNorm x).trans_lt (mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr hx'))
      apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hlt.le)
      rw [← mul_assoc, heq, ← mul_pow]
      exact (projection_separation hP x (N x) hs hprev).trans_lt
        (pow_lt_pow_left₀ hop (norm_nonneg _) (by decide))
  obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  have hfix : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
  have h := kernel n le_rfl (P x) (by rw [hN]; rfl) hx
  rw [hfix, hlast, one_mul] at h
  exact (lt_irrefl _ h)

end Operators

/-- The rank-one value bounds the distance from below for every nonzero projection. -/
theorem value_one_le_distance {n : ℕ} {P : Mat n} (hP : IsStarProjection P) (hr : 0 < P.rank) :
    value 1 n ≤ distance P := by
  obtain ⟨N, hN, hd⟩ := exists_nearest_nilpotent P
  have hn : 0 < n := by
    simpa using hr.trans_le P.rank_le_card_width
  have hne : P ≠ 0 := by
    intro h
    simp [h] at hr
  rw [hd, ← Matrix.l2_opNorm_toEuclideanCLM, map_sub]
  apply lower_bound_of_pow_eq_zero hn (hP.map Matrix.toEuclideanCLM)
  · exact (map_ne_zero_iff Matrix.toEuclideanCLM Matrix.toEuclideanCLM.injective).mpr hne
  · rw [← map_pow, (isNilpotent_iff_pow_eq_zero N).mp hN, map_zero]

end CramerConjecture
