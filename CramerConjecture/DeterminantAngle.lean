module

public import CramerConjecture.DeterminantStep
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the determinant angles

The intermediate determinants cancel modulo 2π. To recover a real equality,
vary the angle up to π/2. At that endpoint every rotated product is -i.
The open lower half-plane gives a continuous argument along the whole path.
-/

open Real Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace CramerConjecture
namespace DetAngle

variable {n m : ℕ} {P : Mat n}

/-- Sum of the principal arguments of the rotated products along a chain. -/
@[expose] public noncomputable def phaseSum (C : PositiveChain P m) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (W t (C.A k) (C.A (k + 1))).arg

private theorem rot_arg {t : ℝ} (ht : 0 < t) (ht' : t ≤ π / 2) :
    (rot t).arg = -t := by
  rw [rot, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

private theorem step_arg {t : ℝ} (ht : 0 < t) (ht' : t ≤ π / 2) {A B : Mat n}
    (h : (W t A B).im < 0) :
    ((W t A B).arg : Angle) = ↑(-t) + (-(↑(D t A).arg : Angle) + ↑(D t B).arg) := by
  have hn : W t A B ≠ 0 := fun he => by rw [he] at h; exact lt_irrefl (0 : ℝ) h
  have hp := right_ne_zero_of_mul (show rot t * (conj (D t A) * D t B) ≠ 0 from hn)
  rw [W, Complex.arg_mul_coe_angle (show rot t ≠ 0 from Complex.exp_ne_zero _) hp,
    Complex.arg_mul_coe_angle (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
    Complex.arg_conj_coe_angle, rot_arg ht ht']

private theorem end_arg (hP : IsStarProjection P) {t : ℝ} (ht : 0 < t) (ht' : t ≤ π / 2) :
    ((D t P).arg : Angle) = ↑((P.rank : ℝ) * (π - 2 * t)) := by
  have hne : rot t ≠ 0 := Complex.exp_ne_zero _
  rw [D, det_one_sub_smul_projection hP, one_sub_coeff, Complex.arg_pow_coe_angle,
    Complex.arg_neg_coe_angle (pow_ne_zero 2 hne), Complex.arg_pow_coe_angle, rot_arg ht ht',
    ← nsmul_eq_mul, Angle.coe_nsmul]
  congr 1
  rw [two_nsmul, ← Angle.coe_add, ← Angle.coe_add]
  congr 1
  ring

/-- The phase is determined modulo a full turn by just the chain endpoints. -/
private theorem phase_mod (C : PositiveChain P m) (hP : IsStarProjection P)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ π / 2)
    (h : ∀ k < m, (W t (C.A k) (C.A (k + 1))).im < 0) :
    (phaseSum C t : Angle) = ↑((P.rank : ℝ) * (π - 2 * t) - m * t) := by
  have aux (j : ℕ) (hj : j ≤ m) :
      ((∑ k ∈ Finset.range j, (W t (C.A k) (C.A (k + 1))).arg : ℝ) : Angle) =
        ((D t (C.A j)).arg : Angle) - ↑((j : ℝ) * t) := by
    induction j with
    | zero => simp [C.first, D]
    | succ j ih =>
      rw [Finset.sum_range_succ, Angle.coe_add, ih (by omega), step_arg ht ht' (h j hj),
        Nat.cast_succ, add_mul, one_mul, Angle.coe_add, Angle.coe_neg]
      abel
  unfold phaseSum
  rw [aux m le_rfl, C.last, end_arg hP ht ht', Angle.coe_sub]

public theorem continuous_W (A B : Mat n) : Continuous fun t => W t A B := by
  have hrot : Continuous rot := by unfold rot; fun_prop
  have hc : Continuous coeff := by unfold coeff; fun_prop
  have hd (M : Mat n) : Continuous fun t => D t M :=
    (continuous_const.sub (hc.smul continuous_const)).matrix_det
  exact hrot.mul ((continuous_star.comp (hd A)).mul (hd B))

private theorem phase_half_pi (C : PositiveChain P m) :
    phaseSum C (π / 2) = -(m * (π / 2)) := by
  have hrot : rot (π / 2) = -Complex.I := by
    rw [rot, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, ← neg_div,
      Complex.exp_neg_pi_div_two_mul_I]
  have hd (A : Mat n) : D (π / 2) A = 1 := by simp [D, coeff, cos_pi_div_two]
  simp [phaseSum, W, hrot, hd, Complex.arg_neg_I]

/-- A continuous real function taking values in 2πℤ cannot start below zero
and end at zero. Otherwise it would take a value strictly between -π and 0. -/
private theorem nonneg_of_zero_angle {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (he : f b = 0)
    (hz : ∀ t ∈ Icc a b, (f t : Angle) = 0) : 0 ≤ f a := by
  by_contra! h
  let y := max (f a) (-(π / 2))
  have hneg : y < 0 := max_lt h (by linarith [Real.pi_pos])
  have hy : y ∈ Icc (f a) (f b) := ⟨le_max_left _ _, he.symm ▸ hneg.le⟩
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hab hf hy
  have hy0 : (y : Angle) = 0 := hty ▸ hz t ht
  have hmin : -(π / 2) ≤ y := le_max_right _ _
  have hreal : (y : Angle).toReal = y :=
    Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [hy0, Angle.toReal_zero] at hreal
  exact hneg.ne hreal.symm

/-- Keeping all rotated products in the lower half-plane removes the ambiguity
modulo 2π. The number of steps m need not equal the dimension n. -/
public theorem phaseSum_eq (C : PositiveChain P m) (hP : IsStarProjection P)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ π / 2)
    (h : ∀ t ∈ Icc θ (π / 2), ∀ k < m, (W t (C.A k) (C.A (k + 1))).im < 0) :
    phaseSum C θ = (P.rank : ℝ) * (π - 2 * θ) - m * θ := by
  have hc : ContinuousOn (phaseSum C) (Icc θ (π / 2)) := by
    apply continuousOn_finsetSum
    intro k hk
    exact Complex.continuousOn_arg.comp (continuous_W _ _).continuousOn fun t ht =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (h t ht k (Finset.mem_range.mp hk)).ne)
  let f (t : ℝ) := phaseSum C t - ((P.rank : ℝ) * (π - 2 * t) - m * t)
  have hf : ContinuousOn f (Icc θ (π / 2)) := hc.sub (by fun_prop)
  have he : f (π / 2) = 0 := by unfold f; rw [phase_half_pi]; ring
  have hz (t : ℝ) (ht : t ∈ Icc θ (π / 2)) : (f t : Angle) = 0 := by
    rw [show f t = phaseSum C t - _ from rfl, Angle.coe_sub,
      phase_mod C hP (hθ.trans_le ht.1) ht.2 (h t ht), sub_self]
  have hn := nonneg_of_zero_angle hθ' hf he hz
  have hp := nonneg_of_zero_angle hθ' hf.neg (by simp [he]) (fun t ht => by simp [hz t ht])
  exact sub_eq_zero.mp (le_antisymm (neg_nonneg.mp hp) hn)

end DetAngle
end CramerConjecture
