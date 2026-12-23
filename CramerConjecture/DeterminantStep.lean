module

public import CramerConjecture.PositiveChain
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The determinant of a single step

A determinant is affine along a rank-at-most-one direction. Applied to two
Hermitian matrices A and B, this converts the sign of a real determinant
into a half-plane condition on their complex determinants.
-/

open Matrix Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace CramerConjecture

variable {n : ℕ}

/-- Factor through the range. For an idempotent the reverse product acts
as the identity on that range. -/
private theorem range_factors (H : Mat n) :
    ∃ (U : Matrix (Fin n) (Fin H.rank) ℂ) (V : Matrix (Fin H.rank) (Fin n) ℂ),
      U * V = H ∧ (H * H = H → V * U = 1) := by
  let S := LinearMap.range H.mulVecLin
  let e : S ≃ₗ[ℂ] (Fin H.rank → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [S, H.finrank_range_mulVecLin])
  let u := S.subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp H.mulVecLin.rangeRestrict
  refine ⟨LinearMap.toMatrix' u, LinearMap.toMatrix' v, ?_, ?_⟩
  · apply Matrix.mulVecLin_injective
    rw [mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix']
    exact LinearMap.ext fun x => by simp [u, v, S]
  · intro h
    have hfix (x : S) : H.mulVecLin.rangeRestrict x.val = x := by
      apply Subtype.ext
      change H.mulVecLin x.val = x.val
      obtain ⟨y, hy⟩ := x.property
      rw [← hy, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, h]
    apply Matrix.mulVecLin_injective
    rw [mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix', mulVecLin_one]
    apply LinearMap.ext
    intro x
    change e (H.mulVecLin.rangeRestrict (e.symm x).val) = x
    rw [hfix, e.apply_symm_apply]

public theorem det_one_sub_smul_projection {P : Mat n} (hP : IsStarProjection P) (z : ℂ) :
    (1 - z • P).det = (1 - z) ^ P.rank := by
  obtain ⟨U, V, h, h'⟩ := range_factors P
  calc
    _ = (1 - (z • U) * V).det := by rw [Matrix.smul_mul, h]
    _ = ((1 - z) • (1 : Mat P.rank)).det := by
      rw [det_one_sub_mul_comm, Matrix.mul_smul, h' hP.isIdempotentElem.eq, sub_smul, one_smul]
    _ = _ := by rw [det_smul, Fintype.card_fin, det_one, mul_one]

/-- The rank-zero case is included because compression can lose a dimension. -/
private theorem det_affine_at_unit {T H : Mat n} (hT : T.det ≠ 0) (hH : H.rank ≤ 1) :
    ∃ b : ℂ, ∀ s : ℂ, (T + s • H).det = T.det + s * b := by
  obtain ⟨U, V, h, _⟩ := range_factors H
  have he (s : ℂ) : (T + s • H).det = T.det * (1 + s • (V * T⁻¹ * U)).det := by
    rw [← Matrix.mul_smul, ← det_add_mul _ _ (isUnit_iff_ne_zero.mpr hT), Matrix.smul_mul, h]
  have : Subsingleton (Fin H.rank) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  cases isEmpty_or_nonempty (Fin H.rank) with
  | inl h0 => exact ⟨0, fun s => by rw [he, det_isEmpty (n := Fin H.rank), mul_one, mul_zero, add_zero]⟩
  | inr h1 =>
    let _ := uniqueOfSubsingleton h1.some
    refine ⟨T.det * (V * T⁻¹ * U) default default, fun s => ?_⟩
    rw [he, det_unique (n := Fin H.rank), Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Translate to an invertible point on the line, unless every member is singular. -/
public theorem det_affine_of_rank_le_one (T : Mat n) {H : Mat n} (hH : H.rank ≤ 1) :
    ∃ b : ℂ, ∀ s : ℂ, (T + s • H).det = T.det + s * b := by
  by_cases hz : ∀ s : ℂ, (T + s • H).det = 0
  · have h : T.det = 0 := by simpa using hz 0
    exact ⟨0, fun s => by rw [hz, h, mul_zero, add_zero]⟩
  push Not at hz
  obtain ⟨u, hu⟩ := hz
  obtain ⟨b, hb⟩ := det_affine_at_unit hu hH
  have h (s : ℂ) : (T + s • H).det = (T + u • H).det + (s - u) * b := by
    rw [← hb, add_assoc, ← add_smul, add_sub_cancel]
  refine ⟨b, fun s => ?_⟩
  have h0 := h 0
  rw [zero_smul, add_zero] at h0
  rw [h, h0]
  ring

namespace DetAngle

/-- The clockwise rotation by t. -/
@[expose] public noncomputable def rot (t : ℝ) := Complex.exp (↑(-t) * Complex.I)

/-- The scalar 1 + exp(-2it), in a form adapted to the norm bound. -/
@[expose] public noncomputable def coeff (t : ℝ) : ℂ := ↑(2 * cos t) * rot t

@[expose] public noncomputable def D (t : ℝ) (A : Mat n) : ℂ := (1 - coeff t • A).det

/-- The phase of each step is read from this complex number. -/
@[expose] public noncomputable def W (t : ℝ) (A B : Mat n) : ℂ :=
  rot t * (conj (D t A) * D t B)

public theorem rot_add_conj (t : ℝ) : rot t + conj (rot t) = ↑(2 * cos t) := by
  rw [Complex.add_conj, rot, Complex.exp_ofReal_mul_I_re, cos_neg]

public theorem rot_mul_conj (t : ℝ) : rot t * conj (rot t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, rot, Complex.norm_exp_ofReal_mul_I]
  simp

public theorem one_sub_coeff (t : ℝ) : 1 - coeff t = -(rot t ^ 2) := by
  rw [coeff, ← rot_add_conj, add_mul, mul_comm (conj _), rot_mul_conj]
  ring

private theorem expand {a b c : ℂ} (hs : a + b = c) (hp : a * b = c) (A B : Mat n) :
    (1 - a • A) * (1 - b • B) = 1 - c • ((1 - A) * B) + a • (B - A) := by
  rw [sub_mul, one_mul, Matrix.smul_mul, mul_sub, mul_one, Matrix.mul_smul, smul_sub,
    smul_smul, hp, sub_mul, one_mul, smul_sub, smul_sub, ← hs]
  module

private theorem conj_D (t : ℝ) {A : Mat n} (ha : IsSelfAdjoint A) :
    conj (D t A) = (1 - conj (coeff t) • A).det := by
  change star (1 - coeff t • A).det = _
  rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, star_sub, star_one,
    star_smul, ha.star_eq]
  rfl

/-- The one-step determinant identity. It holds even if either determinant vanishes. -/
public theorem im_step (t : ℝ) {A B : Mat n} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hr : (B - A).rank ≤ 1) :
    ((W t A B).im : ℂ) = ↑(-sin t) * (1 - (↑(2 * cos t) : ℂ) ^ 2 • ((1 - A) * B)).det := by
  let c := (↑(2 * cos t) : ℂ) ^ 2
  let T : Mat n := 1 - c • ((1 - A) * B)
  have hs : conj (coeff t) + coeff t = c := by
    rw [coeff, map_mul, Complex.conj_ofReal, ← mul_add, add_comm, rot_add_conj]
    exact (sq _).symm
  have hp : conj (coeff t) * coeff t = c := by
    rw [coeff, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, mul_comm (conj _),
      rot_mul_conj, mul_one]
    exact (sq _).symm
  obtain ⟨b, h⟩ := det_affine_of_rank_le_one T hr
  have h₁ : conj (D t A) * D t B = T.det + conj (coeff t) * b := by
    rw [conj_D t ha, D, ← det_mul, expand hs hp, h]
  have h₂ : D t A * conj (D t B) = T.det + coeff t * b := by
    rw [conj_D t hb, D, ← det_mul, expand ((add_comm _ _).trans hs)
      ((mul_comm _ _).trans hp), h]
  have hi : (rot t).im = -sin t := by rw [rot, Complex.exp_ofReal_mul_I_im, sin_neg]
  rw [Complex.im_eq_sub_conj, W, map_mul, map_mul, starRingEnd_self_apply, h₁, h₂,
    ← hi, Complex.im_eq_sub_conj]
  change _ = _ * T.det
  rw [coeff, map_mul, Complex.conj_ofReal]
  ring

private theorem det_pos {A B : Mat n} (ha : 0 ≤ 1 - A) (hb : 0 ≤ B)
    {a : ℝ} (ha' : 0 ≤ a) (h : a * ‖CFC.sqrt (1 - A) * CFC.sqrt B‖ < 1) :
    0 < (1 - (a : ℂ) ^ 2 • ((1 - A) * B)).det := by
  let R := CFC.sqrt (1 - A)
  let S := CFC.sqrt B
  let Z := (a : ℂ) • (R * S)
  have hz : ‖Z‖ < 1 := by
    unfold Z
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha']
    exact h
  have hgram : star Z * Z = S * ((a : ℂ) ^ 2 • ((1 - A) * S)) := by
    have hr : star R = R := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hs : star S = S := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hr' : R * R = 1 - A := CFC.sqrt_mul_sqrt_self _ ha
    unfold Z
    rw [star_smul, star_mul, hs, hr, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, mul_assoc, ← mul_assoc R,
      hr', Matrix.mul_smul]
  have hn : ‖star Z * Z‖ < 1 := by
    rw [← CStarRing.norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide : 2 ≠ 0)
  have hle := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg Z)).mp hn.le
  have hpd := (sub_nonneg.mpr hle).posSemidef.posDef_iff_isUnit.mpr
    (isUnit_one_sub_of_norm_lt_one hn)
  have hdet := hpd.det_pos
  have hs' : S * S = B := CFC.sqrt_mul_sqrt_self _ hb
  rwa [hgram, det_one_sub_mul_comm, Matrix.smul_mul, mul_assoc, hs'] at hdet

/-- A strict corner bound puts the step in the open lower half-plane. -/
public theorem im_neg {t : ℝ} (ht : 0 < t) (ht' : t ≤ π / 2) {A B : Mat n}
    (ha : 0 ≤ A) (ha' : A ≤ 1) (hb : 0 ≤ B) (hr : (B - A).rank ≤ 1)
    (h : 2 * cos t * ‖CFC.sqrt (1 - A) * CFC.sqrt B‖ < 1) : (W t A B).im < 0 := by
  have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [Real.pi_pos], ht'⟩)
  have hp := det_pos (sub_nonneg.mpr ha') hb (by positivity) h
  have he := congrArg Complex.re (im_step t ha.isSelfAdjoint hb.isSelfAdjoint hr)
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi ht
    (by linarith [Real.pi_pos]))) (Complex.pos_iff.mp hp).1

end DetAngle

end CramerConjecture
