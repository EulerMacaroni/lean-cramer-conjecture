module

public import CramerConjecture.TraceBound
import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Nilpotents and flags of orthogonal projections

We use both the kernel flag of a matrix with Nᵐ = 0 and a complete flag
in which the successive subspaces grow by one dimension.
-/

open Module Submodule
open scoped Matrix.Norms.L2Operator

namespace CramerConjecture

variable {n m : ℕ}

/-- An increasing flag of orthogonal projections from zero to the identity.
Only indices from 0 to m enter the flag. Repeated projections are allowed. -/
public structure ProjectionFlag (n m : ℕ) where
  E : ℕ → Mat n
  proj : ∀ k, IsStarProjection (E k)
  first : E 0 = 0
  last : E m = 1
  step : ∀ k < m, E (k + 1) * E k = E k

namespace ProjectionFlag

/-- N takes the range of each projection into the preceding range. -/
@[expose] public def Lowers (F : ProjectionFlag n m) (N : Mat n) : Prop :=
  ∀ k < m, (1 - F.E k) * N * F.E (k + 1) = 0

public theorem Lowers.pow_eq_zero {F : ProjectionFlag n m} {N : Mat n} (h : F.Lowers N) :
    N ^ m = 0 := by
  have kill (k : ℕ) (hk : k ≤ m) : N ^ k * F.E k = 0 := by
    induction k with
    | zero => rw [F.first, mul_zero]
    | succ k ih =>
      have hstep := h k hk
      rw [sub_mul, one_mul, sub_mul, mul_assoc, sub_eq_zero] at hstep
      rw [pow_succ, mul_assoc, hstep, ← mul_assoc, ih (by omega), zero_mul]
  simpa only [F.last, mul_one] using kill m le_rfl

/-- Each corner of X across a step of the flag is bounded by the error X - N. -/
public theorem Lowers.corner_le {F : ProjectionFlag n m} {N : Mat n} (h : F.Lowers N)
    (X : Mat n) {k : ℕ} (hk : k < m) :
    ‖(1 - F.E k) * X * F.E (k + 1)‖ ≤ ‖X - N‖ := by
  calc
    _ = ‖(1 - F.E k) * (X - N) * F.E (k + 1)‖ := by
      rw [mul_sub, sub_mul _ _ (F.E (k + 1)), h k hk, sub_zero]
    _ ≤ ‖(1 - F.E k) * (X - N)‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (F.proj _).norm_le)
    _ ≤ _ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (F.proj _).one_sub.norm_le)

/-- Each step of the flag adds an orthogonal summand. -/
public theorem isStarProjection_sub (F : ProjectionFlag n m) {k : ℕ} (hk : k < m) :
    IsStarProjection (F.E (k + 1) - F.E k) :=
  (F.proj k).sub_of_mul_eq_right (F.proj (k + 1)) (F.step k hk)

public theorem rank_step (F : ProjectionFlag n m) {k : ℕ} (hk : k < m) :
    (F.E (k + 1) - F.E k).rank + (F.E k).rank = (F.E (k + 1)).rank := by
  have h := trace_eq_rank (F.isStarProjection_sub hk)
  rw [Matrix.trace_sub, trace_eq_rank (F.proj _), trace_eq_rank (F.proj _),
    sub_eq_iff_eq_add] at h
  exact_mod_cast h.symm

public theorem sum_rank_sub (F : ProjectionFlag n m) :
    ∑ k ∈ Finset.range m, (F.E (k + 1) - F.E k).rank = n := by
  have aux (j : ℕ) (hj : j ≤ m) :
      ∑ k ∈ Finset.range j, (F.E (k + 1) - F.E k).rank = (F.E j).rank := by
    induction j with
    | zero => simp [F.first]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega), add_comm, F.rank_step hj]
  simpa [F.last] using aux m le_rfl

private noncomputable def ofSubspaces (S : ℕ → Submodule ℂ (Space n))
    (h0 : S 0 = ⊥) (hm : S m = ⊤) (hstep : ∀ k < m, S k ≤ S (k + 1)) :
    ProjectionFlag n m where
  E k := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (S k).starProjection
  proj k := isStarProjection_starProjection.map _
  first := by rw [h0, starProjection_bot, map_zero]
  last := by rw [hm, starProjection_top', map_one]
  step k hk := by
    rw [← map_mul]
    apply congrArg
    apply ContinuousLinearMap.ext
    intro z
    exact starProjection_eq_self_iff.mpr (hstep k hk ((S k).starProjection_apply_mem z))

private theorem lowers_of_subspaces {N : Mat n} (S : ℕ → Submodule ℂ (Space n))
    (h0 : S 0 = ⊥) (hm : S m = ⊤) (hstep : ∀ k < m, S k ≤ S (k + 1))
    (hN : ∀ k < m, ∀ z ∈ S (k + 1), Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) N z ∈ S k) :
    (ofSubspaces S h0 hm hstep).Lowers N := by
  intro k hk
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  apply e.injective
  change e ((1 - e.symm (S k).starProjection) * N * e.symm (S (k + 1)).starProjection) = e 0
  rw [map_mul, map_mul, map_sub, map_one, map_zero, e.apply_symm_apply, e.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro z
  let w := e N ((S (k + 1)).starProjection z)
  change w - (S k).starProjection w = 0
  exact sub_eq_zero.mpr (starProjection_eq_self_iff.mpr
    (hN k hk _ ((S (k + 1)).starProjection_apply_mem z))).symm

end ProjectionFlag

/-- Izumi–Mori, Lemma 4, for square complex matrices. -/
public theorem pow_eq_zero_iff_exists_flag (N : Mat n) (m : ℕ) :
    N ^ m = 0 ↔ ∃ F : ProjectionFlag n m, F.Lowers N := by
  refine ⟨fun hN => ?_, fun ⟨_, h⟩ => h.pow_eq_zero⟩
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) N
  let S (k : ℕ) := LinearMap.ker (T ^ k).toLinearMap
  have h0 : S 0 = ⊥ := by ext z; simp [S]
  have hm : S m = ⊤ := by simp [S, T, ← map_pow, hN]
  have hstep (k : ℕ) (_hk : k < m) : S k ≤ S (k + 1) := by
    intro z hz
    change (T ^ k) z = 0 at hz
    change (T ^ (k + 1)) z = 0
    rw [pow_succ']
    change T ((T ^ k) z) = 0
    rw [hz, map_zero]
  refine ⟨_, ProjectionFlag.lowers_of_subspaces S h0 hm hstep ?_⟩
  intro k _ z hz
  change (T ^ (k + 1)) z = 0 at hz
  rw [pow_succ] at hz
  exact hz

/-- Extend an invariant subspace by one dimension, lowering the new space into it. -/
public theorem exists_lowered_extension (N : Space n →L[ℂ] Space n) (hN : IsNilpotent N)
    (S : Submodule ℂ (Space n)) (hS : finrank ℂ S < n) (hinv : ∀ z ∈ S, N z ∈ S) :
    ∃ T : Submodule ℂ (Space n), S < T ∧ finrank ℂ T ≤ finrank ℂ S + 1 ∧
      ∀ z ∈ T, N z ∈ S := by
  have htop : S ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at hS
    simp [Space] at hS
  have hex : ∃ y, y ∉ S ∧ N y ∈ S := by
    by_contra! h
    apply htop
    apply top_unique
    intro y _
    by_contra hy
    have hout (k : ℕ) : (N ^ k) y ∉ S := by
      induction k with
      | zero => rw [pow_zero]; exact hy
      | succ k ih =>
        rw [pow_succ']
        exact h _ ih
    obtain ⟨k, hk⟩ := hN
    apply hout k
    rw [hk]
    exact S.zero_mem
  obtain ⟨y, hy, hNy⟩ := hex
  have hne : y ≠ 0 := fun h => hy (h.symm ▸ S.zero_mem)
  refine ⟨S ⊔ ℂ ∙ y, ⟨le_sup_left, ?_⟩, ?_, ?_⟩
  · intro h
    exact hy (h (Submodule.mem_sup_right (mem_span_singleton_self y)))
  · have h := S.finrank_sup_add_finrank_inf_eq (ℂ ∙ y)
    rw [finrank_span_singleton hne] at h
    exact (Nat.le_add_right _ _).trans h.le
  · intro z hz
    obtain ⟨x, hx, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_add, map_smul]
    exact S.add_mem (hinv x hx) (S.smul_mem _ hNy)

private theorem exists_lowered_subspaces {T : Space n →L[ℂ] Space n} (hT : IsNilpotent T)
    (m : ℕ) (hm : m ≤ n) :
    ∃ S : ℕ → Submodule ℂ (Space n), S 0 = ⊥ ∧ (∀ k ≤ m, finrank ℂ (S k) = k) ∧
      ∀ k < m, S k ≤ S (k + 1) ∧ ∀ z ∈ S (k + 1), T z ∈ S k := by
  induction m with
  | zero => exact ⟨fun _ => ⊥, rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, h0, hd, hs⟩ := ih (by omega)
    have hinv : ∀ z ∈ S m, T z ∈ S m := by
      cases m with
      | zero => simp [h0]
      | succ k => exact fun z hz => (hs k (by omega)).1 ((hs k (by omega)).2 z hz)
    have hd' := hd m le_rfl
    obtain ⟨V, hlt, hdim, hV⟩ := exists_lowered_extension T hT (S m) (by omega) hinv
    refine ⟨fun i => if i ≤ m then S i else V, by simp [h0], ?_, ?_⟩
    · intro k hk
      let dim (U : Submodule ℂ (Space n)) := finrank ℂ U
      by_cases hkm : k ≤ m
      · exact (congrArg dim (ite_eq_left hkm)).trans (hd k hkm)
      · have := Submodule.finrank_lt_finrank_of_lt hlt
        exact (congrArg dim (ite_eq_right hkm)).trans (show finrank ℂ V = k by omega)
    · intro k hk
      by_cases he : k = m
      · subst k
        simpa using And.intro hlt.le hV
      · simpa only [ite_eq_left (show k ≤ m by omega), ite_eq_left (show k + 1 ≤ m by omega)]
          using hs k (by omega)

/-- A complete flag for N permits one-dimensional steps even when the kernels
of its powers grow by several dimensions at once. -/
public theorem exists_complete_flag {N : Mat n} (hN : IsNilpotent N) :
    ∃ F : ProjectionFlag n n, F.Lowers N ∧ ∀ k ≤ n, (F.E k).rank = k := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  obtain ⟨S, h0, hd, hs⟩ := exists_lowered_subspaces (hN.map e) n le_rfl
  have hn : S n = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [hd, Space])
  let F := ProjectionFlag.ofSubspaces S h0 hn (fun k hk => (hs k hk).1)
  refine ⟨F, ProjectionFlag.lowers_of_subspaces S h0 hn _ (fun k hk => (hs k hk).2), ?_⟩
  intro k hk
  have h : finrank ℂ (LinearMap.range (e (F.E k)).toLinearMap) = k := by
    change finrank ℂ (LinearMap.range (e (e.symm (S k).starProjection)).toLinearMap) = k
    rw [e.apply_symm_apply, Submodule.range_starProjection, hd k hk]
  unfold e at h
  rwa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin] at h

end CramerConjecture
