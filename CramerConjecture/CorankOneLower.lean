module

public import CramerConjecture.CorankOneWeights
public import CramerConjecture.PartialSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lower bound in corank one

Assume a nilpotent beats the proposed distance. Along a flag lowered by
the nilpotent, the squared lengths of the projections of the kernel vector
must then grow strictly faster than Cramer's recurrence allows.
-/

open Module Submodule
open scoped InnerProductSpace

namespace CramerConjecture

variable {n : ℕ} {d : ℝ}

private theorem next_subspace (N : Space n →L[ℂ] Space n) (hN : IsNilpotent N)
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

private theorem strict_error {P N : Space n →L[ℂ] Space n} (hs : ‖P - N‖ < d)
    {S : Submodule ℂ (Space n)} {z : Space n} (hz : z ≠ 0) (hNz : N z ∈ S) :
    ‖Sᗮ.starProjection (P z)‖ < d * ‖z‖ := by
  have hzero : Sᗮ.starProjection (N z) = 0 := by
    rw [starProjection_orthogonal_val, starProjection_eq_self_iff.mpr hNz, sub_self]
  have h := (Sᗮ.norm_starProjection_apply_le ((P - N) z)).trans_lt
    (((P - N).le_opNorm z).trans_lt (mul_lt_mul_of_pos_right hs (norm_pos_iff.mpr hz)))
  change ‖Sᗮ.starProjection (P z - N z)‖ < _ at h
  rwa [map_sub, hzero, sub_zero] at h

private theorem projection_changes {P N : Space n →L[ℂ] Space n} {u : Space n}
    (hP : ∀ z, P z = z - ⟪u, z⟫_ℂ • u) (hs : ‖P - N‖ < d) (hd : d < 1)
    {S T : Submodule ℂ (Space n)} (hst : S < T) (hN : ∀ z ∈ T, N z ∈ S) :
    T.starProjection u - S.starProjection u ≠ 0 := by
  intro he
  obtain ⟨v, hv, hvs⟩ := Set.exists_of_ssubset (show (S : Set (Space n)) ⊂ T from hst)
  let z := v - S.starProjection v
  have hzt : z ∈ T := T.sub_mem hv (hst.le (S.starProjection_apply_mem v))
  have hzs : z ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
  have hz : z ≠ 0 := fun h => hvs (starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm)
  have hinner := T.starProjection_inner_eq_zero u z hzt
  rw [sub_eq_zero.mp he, inner_sub_left,
    (S.mem_orthogonal z).mp hzs _ (S.starProjection_apply_mem u), sub_zero] at hinner
  have h := strict_error hs hz (hN z hzt)
  rw [hP, hinner, zero_smul, sub_zero, starProjection_eq_self_iff.mpr hzs] at h
  exact (not_lt.mpr (mul_le_of_le_one_left (norm_nonneg z) hd.le)) h

private theorem inner_self_sq (x : Space n) : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K x

private theorem norm_sq_combination {x y : Space n} {c : ℝ}
    (h : ⟪x, y⟫_ℂ = (c : ℂ)) (l m : ℝ) :
    ‖(l : ℂ) • x - (m : ℂ) • y‖ ^ 2 =
      l ^ 2 * ‖x‖ ^ 2 - 2 * l * m * c + m ^ 2 * ‖y‖ ^ 2 := by
  have h' : ⟪y, x⟫_ℂ = (c : ℂ) := by rw [← inner_conj_symm, h, Complex.conj_ofReal]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  rw [← inner_self_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, h, h', inner_self_sq]
  ring

private theorem projection_inner (S : Submodule ℂ (Space n)) (u : Space n) :
    ⟪u, S.starProjection u⟫_ℂ = ((‖S.starProjection u‖ ^ 2 : ℝ) : ℂ) := by
  have h := S.starProjection_inner_eq_zero u _ (S.starProjection_apply_mem u)
  rw [inner_sub_left, sub_eq_zero, inner_self_sq] at h
  rw [h, Complex.ofReal_pow]

private theorem increment_orthogonal {S T : Submodule ℂ (Space n)} (hst : S ≤ T) (u : Space n) :
    T.starProjection u - S.starProjection u ∈ Sᗮ := by
  apply (S.mem_orthogonal' _).mpr
  intro z hz
  have h₁ := S.starProjection_inner_eq_zero u z hz
  have h₂ := T.starProjection_inner_eq_zero u z (hst hz)
  rw [inner_sub_left] at h₁ h₂ ⊢
  rw [← sub_eq_zero.mp h₁, ← sub_eq_zero.mp h₂, sub_self]

private theorem faster_step (w : CorankOneWeights n d) {k : ℕ} (hk : k < n)
    {a b : ℝ} (ha : w.s k ≤ a) (ha1 : a ≤ 1)
    (h : d ^ 4 * a < (b - (1 - d ^ 2)) * (d ^ 2 - (1 - d ^ 2) * a)) :
    w.s (k + 1) < b := by
  have hK : 0 ≤ d ^ 2 - (1 - d ^ 2) * a := by
    have hpos : 0 < 1 - d ^ 2 := by nlinarith [w.pos, w.lt_one]
    nlinarith only [ha1, hpos, w.half]
  apply lt_of_mul_lt_mul_right _ (mul_nonneg hK (w.denom k hk).le)
  have h₁ := mul_lt_mul_of_pos_right h (w.denom k hk)
  have h₂ := mul_le_mul_of_nonneg_left ha (show 0 ≤ d ^ 6 by positivity)
  linear_combination h₁ + h₂ + (d ^ 2 - (1 - d ^ 2) * a) * w.recurrence k hk

private theorem corner_bound (w : CorankOneWeights n d)
    {a h : ℝ} (hh : 0 < h)
    (hl : let L := d ^ 2 - a + a ^ 2
          let c := L * h - h * a * a
          L ^ 2 * h - 2 * L * c * h + c ^ 2 * (1 - a) <
            d ^ 2 * (L ^ 2 * h + (h * a) ^ 2 * a)) :
    d ^ 4 * a < (a + h - (1 - d ^ 2)) * (d ^ 2 - (1 - d ^ 2) * a) := by
  have hL : 0 < d ^ 2 - a + a ^ 2 := by nlinarith [w.half, sq_nonneg (a - 1 / 2)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hh hL).le
  dsimp only at hl
  linear_combination hl

/-- Test the corner from T to the orthogonal complement of S on a linear combination
of the new component e and the old projection p of the kernel vector. -/
private theorem corner_test (w : CorankOneWeights n d)
    {P N : Space n →L[ℂ] Space n} {u : Space n} (hu : ‖u‖ = 1)
    (hP : ∀ z, P z = z - ⟪u, z⟫_ℂ • u) (hs : ‖P - N‖ < d)
    {S T : Submodule ℂ (Space n)} (hst : S ≤ T) (hN : ∀ z ∈ T, N z ∈ S)
    {e : Space n} (het : e ∈ T) (hes : e ∈ Sᗮ) (hne : e ≠ 0)
    (hue : ⟪u, e⟫_ℂ = ((‖e‖ ^ 2 : ℝ) : ℂ)) :
    let a := ‖S.starProjection u‖ ^ 2
    d ^ 4 * a < (a + ‖e‖ ^ 2 - (1 - d ^ 2)) * (d ^ 2 - (1 - d ^ 2) * a) := by
  let p := S.starProjection u
  let a := ‖p‖ ^ 2
  let h := ‖e‖ ^ 2
  let L := d ^ 2 - a + a ^ 2
  let c := L * h - h * a * a
  let z := (L : ℂ) • e - ((h * a : ℝ) : ℂ) • p
  have hp : p ∈ S := S.starProjection_apply_mem u
  have hep : ⟪e, p⟫_ℂ = 0 := (S.mem_orthogonal' e).mp hes p hp
  have hL : 0 < L := by unfold L; nlinarith [w.half, sq_nonneg (a - 1/2)]
  have hh : 0 < h := pow_pos (norm_pos_iff.mpr hne) _
  have ha : 0 ≤ a := sq_nonneg _
  have hz : ‖z‖ ^ 2 = L ^ 2 * h + (h * a) ^ 2 * a := by
    have he : ⟪e, p⟫_ℂ = ((0 : ℝ) : ℂ) := by simpa using hep
    simpa only [mul_zero, sub_zero] using norm_sq_combination he L (h * a)
  have hz0 : z ≠ 0 := by
    have hpos : 0 < ‖z‖ ^ 2 := by rw [hz]; positivity
    exact fun hzero => by simp [hzero] at hpos
  have hzt : z ∈ T := T.sub_mem (T.smul_mem _ het) (T.smul_mem _ (hst hp))
  have huz : ⟪u, z⟫_ℂ = (c : ℂ) := by
    unfold z p
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hue, projection_inner]
    simp only [c, h, a, p, Complex.ofReal_sub, Complex.ofReal_mul]
  have hzp : Sᗮ.starProjection (P z) = (L : ℂ) • e - (c : ℂ) • (u - p) := by
    have hp0 : Sᗮ.starProjection p = 0 := by
      rw [starProjection_orthogonal_val, starProjection_eq_self_iff.mpr hp, sub_self]
    rw [hP, huz, map_sub, map_smul]
    unfold z
    rw [map_sub, map_smul, map_smul, starProjection_eq_self_iff.mpr hes, hp0,
      smul_zero, sub_zero, starProjection_orthogonal_val]
  have htail : ‖u - p‖ ^ 2 = 1 - a := by
    have hup : ⟪u, p⟫_ℂ = (a : ℂ) := projection_inner S u
    have h := norm_sq_combination hup 1 1
    simp only [Complex.ofReal_one, one_smul, hu] at h
    change ‖u - p‖ ^ 2 = 1 ^ 2 * 1 ^ 2 - 2 * 1 * 1 * a + 1 ^ 2 * a at h
    linarith
  have hetail : ⟪e, u - p⟫_ℂ = (h : ℂ) := by
    rw [inner_sub_right, hep, sub_zero, ← inner_conj_symm, hue, Complex.conj_ofReal]
  have hstrict :=
    pow_lt_pow_left₀ (strict_error hs hz0 (hN z hzt)) (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [hzp, norm_sq_combination hetail, htail, mul_pow, hz] at hstrict
  exact corner_bound w (a := a) hh hstrict

private theorem strict_growth (w : CorankOneWeights n d)
    {P N : Space n →L[ℂ] Space n} {u : Space n} (hu : ‖u‖ = 1)
    (hP : ∀ z, P z = z - ⟪u, z⟫_ℂ • u) (hs : ‖P - N‖ < d)
    {S T : Submodule ℂ (Space n)} (hst : S < T) (hN : ∀ z ∈ T, N z ∈ S)
    {k : ℕ} (hk : k < n) (ha : w.s k ≤ ‖S.starProjection u‖ ^ 2) :
    w.s (k + 1) < ‖T.starProjection u‖ ^ 2 := by
  let e := T.starProjection u - S.starProjection u
  have het : e ∈ T :=
    T.sub_mem (T.starProjection_apply_mem u) (hst.le (S.starProjection_apply_mem u))
  have hes : e ∈ Sᗮ := increment_orthogonal hst.le u
  have he0 : e ≠ 0 := projection_changes hP hs w.lt_one hst hN
  have hsq : ‖T.starProjection u‖ ^ 2 = ‖S.starProjection u‖ ^ 2 + ‖e‖ ^ 2 := by
    have hp := (S.mem_orthogonal e).mp hes _ (S.starProjection_apply_mem u)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp
    simpa only [e, add_sub_cancel, sq] using h
  have hue : ⟪u, e⟫_ℂ = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪u, T.starProjection u - S.starProjection u⟫_ℂ = _
    rw [inner_sub_right, projection_inner, projection_inner, hsq, Complex.ofReal_add,
      add_sub_cancel_left]
  have ha1 : ‖S.starProjection u‖ ^ 2 ≤ 1 := by
    simpa [hu] using pow_le_pow_left₀ (norm_nonneg _) (S.norm_starProjection_apply_le u) 2
  rw [hsq]
  exact faster_step w hk ha ha1 (corner_test w hu hP hs hst.le hN het hes he0 hue)

public theorem corank_one_lower_bound (w : CorankOneWeights n d) (hn : 0 < n)
    {P N : Space n →L[ℂ] Space n} {u : Space n} (hu : ‖u‖ = 1)
    (hP : ∀ z, P z = z - ⟪u, z⟫_ℂ • u) (hN : IsNilpotent N) :
    d ≤ ‖P - N‖ := by
  by_contra! hs
  have flag (k : ℕ) (hk : k ≤ n) :
      ∃ S : Submodule ℂ (Space n), finrank ℂ S ≤ k ∧ (∀ z ∈ S, N z ∈ S) ∧
        (0 < k → w.s k < ‖S.starProjection u‖ ^ 2) := by
    induction k with
    | zero => exact ⟨⊥, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hdim, hinv, hlen⟩ := ih (by omega)
      obtain ⟨T, hst, hdim', hNT⟩ := next_subspace N hN S (by omega) hinv
      have ha : w.s k ≤ ‖S.starProjection u‖ ^ 2 := by
        by_cases h : k = 0
        · rw [h, w.zero]
          exact sq_nonneg _
        exact (hlen (by omega)).le
      exact ⟨T, by omega, fun z hz => hst.le (hNT z hz),
        fun _ => strict_growth w hu hP hs hst hNT hk ha⟩
  obtain ⟨S, _, _, hlen⟩ := flag n le_rfl
  have h := hlen hn
  rw [w.last] at h
  exact h.not_ge (by
    simpa [hu] using pow_le_pow_left₀ (norm_nonneg _) (S.norm_starProjection_apply_le u) 2)

end CramerConjecture
