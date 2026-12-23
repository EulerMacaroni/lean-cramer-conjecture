module

public import CramerConjecture.Distance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cramer's recurrence in corank one

At angle θ = (n - 1)π/(3n - 2), the angular step φ = π - 3θ satisfies
nφ = π - 2θ. The squared lengths sₖ = d sin(kφ) / sin(θ + kφ) therefore
start at zero and end at one. The same recurrence governs both bounds.
-/

public section

open Real

namespace CramerConjecture

/-- Squared lengths s and coefficients t for the basis of weighted differences.
The positive denominator allows comparison at each step, including when n = 2. -/
structure CorankOneWeights (n : ℕ) (d : ℝ) where
  s : ℕ → ℝ
  t : ℕ → ℝ
  pos : 0 < d
  half : 1 / 2 ≤ d ^ 2
  lt_one : d < 1
  zero : s 0 = 0
  last : s n = 1
  denom : ∀ k < n, 0 < d ^ 2 - (1 - d ^ 2) * s k
  scale : ∀ k < n, t k * (d ^ 2 - (1 - d ^ 2) * s k) = d ^ 2
  step : ∀ k < n, s (k + 1) = 1 - d ^ 2 + d ^ 2 * t k * s k

variable {n : ℕ} {d : ℝ}

namespace CorankOneWeights

theorem recurrence (w : CorankOneWeights n d) (k : ℕ) (hk : k < n) :
    (w.s (k + 1) - (1 - d ^ 2)) * (d ^ 2 - (1 - d ^ 2) * w.s k) =
      d ^ 4 * w.s k := by
  rw [w.step k hk]
  linear_combination d ^ 2 * w.s k * w.scale k hk

theorem increasing (w : CorankOneWeights n d) (k : ℕ) (hk : k < n) :
    w.s k < w.s (k + 1) := by
  have h : 0 < (1 - d ^ 2) * (d ^ 2 - w.s k + w.s k ^ 2) :=
    mul_pos (by nlinarith [w.pos, w.lt_one]) (by nlinarith [w.half, sq_nonneg (w.s k - 1 / 2)])
  apply lt_of_mul_lt_mul_right _ (w.denom k hk).le
  linear_combination h - w.recurrence k hk

end CorankOneWeights

private theorem sine_recurrence {θ d : ℝ} (hd : 2 * d * cos θ = 1) (x : ℝ) :
    d * sin (θ + x) - (1 - d ^ 2) * sin x = d ^ 2 * sin (θ + (x + (π - 3 * θ))) ∧
    d * sin (x + (π - 3 * θ)) = (1 - d ^ 2) * sin (θ + (x + (π - 3 * θ))) +
      d ^ 2 * sin x := by
  have step (y : ℝ) : d * (sin (y + θ) + sin (y - θ)) = sin y := by
    rw [sin_add, sin_sub]
    linear_combination sin y * hd
  have h₁ := step x
  have h₂ := step (θ - x)
  have h₃ := step (2 * θ - x)
  rw [add_comm x θ, show x - θ = -(θ - x) by ring, sin_neg] at h₁
  rw [show θ - x + θ = 2 * θ - x by ring, show θ - x - θ = -x by ring, sin_neg] at h₂
  rw [show 2 * θ - x + θ = 3 * θ - x by ring,
    show 2 * θ - x - θ = θ - x by ring] at h₃
  rw [show θ + (x + (π - 3 * θ)) = π - (2 * θ - x) by ring, sin_pi_sub,
    show x + (π - 3 * θ) = π - (3 * θ - x) by ring, sin_pi_sub]
  constructor
  · linear_combination h₁ - d * h₂
  · linear_combination h₃ + d * h₂

private theorem weights_of_angle {θ : ℝ} (hθ : π / 4 ≤ θ) (hθ' : θ < π / 3)
    (hend : (n : ℝ) * (π - 3 * θ) = π - 2 * θ) :
    Nonempty (CorankOneWeights n ((2 * cos θ)⁻¹)) := by
  let d := (2 * cos θ)⁻¹
  let φ := π - 3 * θ
  have hpos : 0 < θ := by linarith [pi_pos]
  have hφ : 0 < φ := by unfold φ; linarith
  have hc : 1 / 2 < cos θ := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos]) hθ'
  have hc' : cos θ ≤ √2 / 2 := by
    rw [← cos_pi_div_four]
    exact strictAntiOn_cos.antitoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨hpos.le, by linarith [pi_pos]⟩ hθ
  have hd : 0 < d := by unfold d; exact inv_pos.mpr (by linarith)
  have hmul : 2 * d * cos θ = 1 := by
    rw [mul_comm 2, mul_assoc]
    exact inv_mul_cancel₀ (by linarith)
  have hd1 : d < 1 := by nlinarith
  have hd2 : 1 / 2 ≤ d ^ 2 := by
    have h : 1 ≤ d * √2 := by nlinarith
    have hh := pow_le_pow_left₀ zero_le_one h 2
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hh
    linarith
  let v (k : ℕ) := sin (θ + k * φ)
  have hv (k : ℕ) (hk : k ≤ n) : 0 < v k := by
    have hkn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ n) hφ.le
    change (n : ℝ) * φ = _ at hend
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  let s (k : ℕ) := d * sin (k * φ) / v k
  let t (k : ℕ) := v k / (d * v (k + 1))
  have rel (k : ℕ) :
      d * v k - (1 - d ^ 2) * sin (k * φ) = d ^ 2 * v (k + 1) ∧
      d * sin (((k + 1 : ℕ) : ℝ) * φ) = (1 - d ^ 2) * v (k + 1) + d ^ 2 * sin (k * φ) := by
    simpa only [v, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      sine_recurrence hmul (k * φ)
  have denom (k : ℕ) (hk : k < n) :
      d ^ 2 - (1 - d ^ 2) * s k = d ^ 3 * v (k + 1) / v k := by
    have := hv k hk.le
    unfold s
    field_simp
    linear_combination (rel k).1
  change Nonempty (CorankOneWeights n d)
  refine ⟨⟨s, t, hd, hd2, hd1, by simp [s], ?_, ?_, ?_, ?_⟩⟩
  · have h := hv n le_rfl
    apply (div_eq_one_iff_eq h.ne').mpr
    unfold v
    change (n : ℝ) * φ = _ at hend
    rw [hend, sin_pi_sub, show θ + (π - 2 * θ) = π - θ by ring, sin_pi_sub, sin_two_mul]
    linear_combination sin θ * hmul
  · intro k hk
    rw [denom k hk]
    have := hv k hk.le
    have := hv (k + 1) hk
    positivity
  · intro k hk
    rw [denom k hk]
    have := hv k hk.le
    have := hv (k + 1) hk
    unfold t
    field_simp
  · intro k hk
    have := hv k hk.le
    have := hv (k + 1) hk
    unfold s t
    field_simp
    rw [mul_comm φ (k : ℝ)]
    linear_combination (rel k).2

theorem exists_corank_one_weights (hn : 2 ≤ n) :
    Nonempty (CorankOneWeights n (value (n - 1) n)) := by
  unfold value
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) + 2 * (n - 1 : ℝ) := by linarith
  apply weights_of_angle
  · rw [le_div_iff₀ hden]
    nlinarith [pi_pos]
  · rw [div_lt_iff₀ hden]
    linarith [pi_pos]
  · have h := div_mul_cancel₀ (((n : ℝ) - 1) * π) hden.ne'
    linear_combination -h

end CramerConjecture
