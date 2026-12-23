module

public import CramerConjecture.NilpotentFlag
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Compressing a flag to a chain of positive matrices

Izumi and Mori, Lemma 7 (arXiv:2406.09234). For positive X, a flag E
gives the increasing chain Aₖ = √X Eₖ √X. The sum of the ranks of the
increments is at most n, the matrix dimension. The adjacent terms of
this chain determine the corner norms exactly.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace CramerConjecture

variable {n m : ℕ}

/-- An increasing chain from zero to X satisfying the finite-dimensional
rank constraint of Izumi and Mori. Only indices 0 through m are used. -/
public structure PositiveChain (X : Mat n) (m : ℕ) where
  A : ℕ → Mat n
  first : A 0 = 0
  last : A m = X
  step : ∀ k < m, A k ≤ A (k + 1)
  sum_rank_le : ∑ k ∈ Finset.range m, (A (k + 1) - A k).rank ≤ n

namespace PositiveChain

variable {X : Mat n} (C : PositiveChain X m)

public theorem mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : C.A i ≤ C.A j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (C.step j hj)

public theorem nonneg {i : ℕ} (hi : i ≤ m) : 0 ≤ C.A i :=
  C.first ▸ C.mono (Nat.zero_le i) hi

public theorem le_end {i : ℕ} (hi : i ≤ m) : C.A i ≤ X :=
  (C.mono hi le_rfl).trans_eq C.last

end PositiveChain

private theorem rank_sandwich_le (Y U V : Mat n) :
    (Y * V * Y - Y * U * Y).rank ≤ (V - U).rank := by
  rw [← sub_mul, ← mul_sub]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

namespace ProjectionFlag

/-- The positive chain obtained by compressing a flag with the square root of X. -/
@[expose] public noncomputable def compress (F : ProjectionFlag n m) {X : Mat n}
    (hX : 0 ≤ X) : PositiveChain X m where
  A k := CFC.sqrt X * F.E k * CFC.sqrt X
  first := by rw [F.first, mul_zero, zero_mul]
  last := by rw [F.last, mul_one, CFC.sqrt_mul_sqrt_self X hX]
  step k hk := by
    have h : F.E k ≤ F.E (k + 1) := sub_nonneg.mp (F.isStarProjection_sub hk).nonneg
    simpa only [(CFC.sqrt_nonneg X).isSelfAdjoint.star_eq] using
      star_left_conjugate_le_conjugate h (CFC.sqrt X)
  sum_rank_le := by
    refine le_trans ?_ F.sum_rank_sub.le
    exact Finset.sum_le_sum fun _ _ => rank_sandwich_le _ _ _

/-- For a projection the compression is simply P Eₖ P. -/
public theorem compress_projection (F : ProjectionFlag n m) {P : Mat n}
    (hP : IsStarProjection P) (k : ℕ) :
    (F.compress hP.nonneg).A k = P * F.E k * P := by
  have hs : CFC.sqrt P = P :=
    (CFC.sqrt_eq_iff P P hP.nonneg hP.nonneg).mpr hP.isIdempotentElem.eq
  change CFC.sqrt P * F.E k * CFC.sqrt P = _
  rw [hs]

public theorem rank_compress_sub_le (F : ProjectionFlag n m) {X : Mat n}
    (hX : 0 ≤ X) (k : ℕ) :
    ((F.compress hX).A (k + 1) - (F.compress hX).A k).rank ≤
      (F.E (k + 1) - F.E k).rank :=
  rank_sandwich_le _ _ _

end ProjectionFlag

/-- Replacing either factor by its appropriate positive absolute value
preserves the norm of the product. -/
private theorem norm_mul_eq_sqrt (L R : Mat n) :
    ‖L * R‖ = ‖CFC.sqrt (star L * L) * CFC.sqrt (R * star R)‖ := by
  have hs (A : Mat n) : star (CFC.sqrt A) = CFC.sqrt A :=
    (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  calc
    ‖L * R‖ = ‖CFC.sqrt (star L * L) * R‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), CStarRing.norm_sq, CStarRing.norm_sq,
        star_mul, star_mul, hs (star L * L), mul_assoc, mul_assoc,
        ← mul_assoc (star L), ← mul_assoc (CFC.sqrt _),
        CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg L)]
    _ = _ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), CStarRing.norm_sq', CStarRing.norm_sq',
        star_mul, star_mul, hs (R * star R), mul_assoc, mul_assoc,
        ← mul_assoc R, ← mul_assoc (CFC.sqrt (R * star R)),
        CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg R)]

namespace ProjectionFlag

/-- Izumi–Mori, Lemma 7. The norm of a corner equals the norm of a product
of positive square roots from two consecutive terms in the chain. -/
public theorem corner_norm_eq (F : ProjectionFlag n m) {X : Mat n} (hX : 0 ≤ X)
    (k : ℕ) :
    ‖(1 - F.E k) * X * F.E (k + 1)‖ =
      ‖CFC.sqrt (X - (F.compress hX).A k) * CFC.sqrt ((F.compress hX).A (k + 1))‖ := by
  let Y := CFC.sqrt X
  have hY : star Y = Y := (CFC.sqrt_nonneg X).isSelfAdjoint.star_eq
  have hsq : Y * Y = X := CFC.sqrt_mul_sqrt_self X hX
  let L := (1 - F.E k) * Y
  let R := Y * F.E (k + 1)
  have hL : star L * L = X - (F.compress hX).A k := by
    have hp := (F.proj k).one_sub
    change star ((1 - F.E k) * Y) * ((1 - F.E k) * Y) = X - Y * F.E k * Y
    rw [star_mul, hY, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc Y,
      hp.isIdempotentElem.eq, mul_sub, mul_one, sub_mul, hsq]
  have hR : R * star R = (F.compress hX).A (k + 1) := by
    have hp := F.proj (k + 1)
    change Y * F.E (k + 1) * star (Y * F.E (k + 1)) = Y * F.E (k + 1) * Y
    rw [star_mul, hY, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc Y,
      hp.isIdempotentElem.eq]
  have he : (1 - F.E k) * X * F.E (k + 1) = L * R := by
    unfold L R
    rw [← mul_assoc, mul_assoc (1 - F.E k) Y, hsq]
  rw [he, norm_mul_eq_sqrt, hL, hR]

end ProjectionFlag

/-- A nilpotent of index at most m gives an m-step chain. No assumption on
the individual ranks of the steps is needed here. -/
public theorem exists_chain_of_pow_eq_zero {X N : Mat n} (hX : 0 ≤ X) (hN : N ^ m = 0) :
    ∃ C : PositiveChain X m, ∀ k < m,
      ‖CFC.sqrt (X - C.A k) * CFC.sqrt (C.A (k + 1))‖ ≤ ‖X - N‖ := by
  obtain ⟨F, hF⟩ := (pow_eq_zero_iff_exists_flag N m).mp hN
  refine ⟨F.compress hX, fun k hk => ?_⟩
  rw [← F.corner_norm_eq hX]
  exact hF.corner_le X hk

private theorem mul_sqrt_of_le_projection {P B : Mat n} (hP : IsStarProjection P)
    (hB : 0 ≤ B) (hle : B ≤ P) : P * CFC.sqrt B = CFC.sqrt B := by
  have h : (1 - P) * CFC.sqrt B = 0 := by
    rw [← mul_star_self_eq_zero, star_mul, (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq,
      ← mul_assoc, mul_assoc (1 - P), CFC.sqrt_mul_sqrt_self B hB,
      sub_mul, one_mul, (hP.mul_right_and_mul_left_of_nonneg_of_le hB hle).2,
      sub_self, zero_mul]
  rw [sub_mul, one_mul, sub_eq_zero] at h
  exact h.symm

private theorem norm_sqrt_mul_sq {X : Mat n} (hX : 0 ≤ X) (R : Mat n) :
    ‖CFC.sqrt X * R‖ ^ 2 = ‖star R * (X * R)‖ := by
  rw [CStarRing.norm_sq, star_mul, (CFC.sqrt_nonneg X).isSelfAdjoint.star_eq,
    mul_assoc, ← mul_assoc (CFC.sqrt X), CFC.sqrt_mul_sqrt_self X hX]

namespace PositiveChain

/-- For a chain ending at a projection, the adjacent norm in Izumi and Mori
can be written using the identity in place of the endpoint. -/
public theorem norm_step_eq {P : Mat n} (C : PositiveChain P m) (hP : IsStarProjection P)
    {k : ℕ} (hk : k < m) :
    ‖CFC.sqrt (P - C.A k) * CFC.sqrt (C.A (k + 1))‖ =
      ‖CFC.sqrt (1 - C.A k) * CFC.sqrt (C.A (k + 1))‖ := by
  have h := C.le_end hk.le
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sqrt_mul_sq (sub_nonneg.mpr h),
    norm_sqrt_mul_sq (sub_nonneg.mpr (h.trans hP.le_one)), sub_mul, sub_mul, one_mul,
    mul_sqrt_of_le_projection hP (C.nonneg hk) (C.le_end hk)]

end PositiveChain

/-- A complete flag gives the forward reduction with at most rank one per step.
This is the chain needed for the lower bound at arbitrary rank. -/
public theorem exists_chain_of_nilpotent {P N : Mat n} (hP : IsStarProjection P)
    (hN : IsNilpotent N) :
    ∃ C : PositiveChain P n, (∀ k < n, (C.A (k + 1) - C.A k).rank ≤ 1) ∧
      ∀ k < n, ‖CFC.sqrt (1 - C.A k) * CFC.sqrt (C.A (k + 1))‖ ≤ ‖P - N‖ := by
  obtain ⟨F, hF, hd⟩ := exists_complete_flag hN
  refine ⟨F.compress hP.nonneg, fun k hk => ?_, fun k hk => ?_⟩
  · have h := F.rank_step hk
    rw [hd _ hk.le, hd _ hk] at h
    exact (F.rank_compress_sub_le hP.nonneg k).trans (by omega)
  · rw [← PositiveChain.norm_step_eq _ hP hk, ← F.corner_norm_eq hP.nonneg]
    exact hF.corner_le P hk

/-- It suffices for a lower bound to find one large step in each such chain. -/
public theorem le_distance_of_chain_bound {P : Mat n} (hP : IsStarProjection P) {d : ℝ}
    (bound : ∀ C : PositiveChain P n, (∀ k < n, (C.A (k + 1) - C.A k).rank ≤ 1) →
      ∃ k < n, d ≤ ‖CFC.sqrt (1 - C.A k) * CFC.sqrt (C.A (k + 1))‖) :
    d ≤ distance P := by
  obtain ⟨N, hN, he⟩ := exists_nearest_nilpotent P
  obtain ⟨C, hr, hstep⟩ := exists_chain_of_nilpotent hP hN
  obtain ⟨k, hk, hd⟩ := bound C hr
  exact (hd.trans (hstep k hk)).trans_eq he.symm

end CramerConjecture
