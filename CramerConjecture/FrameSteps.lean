module

public import CramerConjecture.FrameCompletion
public import CramerConjecture.FrameWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Constructing a frame one term at a time

The remainder has one active direction of weight p, and m mutually
orthogonal unused directions of weight one. A crossing replaces the
active direction and one unused direction by a single new direction.
-/

open Module Submodule
open scoped InnerProductSpace

namespace CramerConjecture
namespace Frame

variable {n : ℕ} {P : Space n →L[ℂ] Space n} {d : ℝ}

/-- An orthonormal family in the range of P with one distinguished member. -/
public structure Directions (P : Space n →L[ℂ] Space n) (m : ℕ) where
  u : Space n
  f : ℕ → Space n
  fix : P u = u
  fixed : ∀ i < m, P (f i) = f i
  unit : ⟪u, u⟫_ℂ = 1
  units : ∀ i < m, ⟪f i, f i⟫_ℂ = 1
  orth : ∀ i < m, ⟪f i, u⟫_ℂ = 0
  ortho : ∀ i < m, ∀ j < m, i ≠ j → ⟪f i, f j⟫_ℂ = 0

namespace Directions

variable {m : ℕ} {p q : ℝ}

@[expose] public noncomputable def rem (F : Directions P m) (p : ℝ) (x : Space n) :=
  part F.f m x + ((p : ℂ) * ⟪F.u, x⟫_ℂ) • F.u

private theorem rem_smul (F : Directions P m) (p : ℝ) (c : ℂ) :
    F.rem p (c • F.u) = ((p : ℂ) * c) • F.u := by
  have hz : part F.f m (c • F.u) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [inner_smul_right, F.orth i (Finset.mem_range.mp hi), mul_zero, zero_smul]
  rw [rem, hz, zero_add, inner_smul_right, F.unit, mul_one]

/-- Consume p - q in the active direction, without using any other direction. -/
public theorem within (F : Directions P m) (hp : 0 < p) (hlt : q < p)
    (he : p * (1 - q) = d ^ 2) {k : ℕ} (h : Decomposes P d k (F.rem q)) :
    Decomposes P d (k + 1) (F.rem p) := by
  let l : ℂ := ↑(Real.sqrt (p - q))
  have hl : l ^ 2 = (p : ℂ) - q := by
    unfold l
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hlt.le), Complex.ofReal_sub]
  have hc : (starRingEnd ℂ) l = l := Complex.conj_ofReal _
  refine prepend (v := l • F.u) (y := F.u) (z := (p : ℂ) • F.u)
    (by rw [map_smul, F.fix]) F.fix (by rw [map_smul, F.fix]) ?_ ?_ ?_ ?_ h
  · intro x
    rw [rem, rem, inner_smul_left, hc, smul_smul, add_assoc, ← add_smul]
    have hh : (q : ℂ) * ⟪F.u, x⟫_ℂ + l * ⟪F.u, x⟫_ℂ * l = (p : ℂ) * ⟪F.u, x⟫_ℂ := by
      linear_combination ⟪F.u, x⟫_ℂ * hl
    rw [hh]
  · simpa using (F.rem_smul p 1).symm
  · rw [rem_smul, ← sub_smul]
    have hh : (p : ℂ) * (1 - q) = (d : ℂ) ^ 2 := by exact_mod_cast he
    rw [← hh]
    module
  · rw [inner_smul_left, inner_smul_right, F.unit, hc, mul_one]
    have hne : l ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    exact mul_ne_zero hne (Complex.ofReal_ne_zero.mpr hp.ne')

private noncomputable def plane (F : Directions P (m + 1)) (a b : ℝ) : Space n :=
  (a : ℂ) • F.u + (b : ℂ) • F.f m

variable (F : Directions P (m + 1))

private theorem plane_fix (a b : ℝ) : P (F.plane a b) = F.plane a b := by
  rw [plane, map_add, map_smul, map_smul, F.fix, F.fixed m (by omega)]

private theorem plane_orth (a b : ℝ) (i : ℕ) (hi : i < m) :
    ⟪F.f i, F.plane a b⟫_ℂ = 0 := by
  rw [plane, inner_add_right, inner_smul_right, inner_smul_right,
    F.orth i (by omega), F.ortho i (by omega) m (by omega) hi.ne, mul_zero, mul_zero, add_zero]

private theorem plane_inner (a b c t : ℝ) :
    ⟪F.plane a b, F.plane c t⟫_ℂ = ↑(a * c + b * t) := by
  have ho : ⟪F.u, F.f m⟫_ℂ = 0 := by rw [← inner_conj_symm, F.orth m (by omega), map_zero]
  simp only [plane, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, F.unit, F.units m (by omega), F.orth m (by omega), ho,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem rem_plane (p c t : ℝ) :
    F.rem p (F.plane c t) = F.plane (p * c) t := by
  have hz : part F.f m (F.plane c t) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [F.plane_orth c t i (Finset.mem_range.mp hi), zero_smul]
  have ho : ⟪F.u, F.f m⟫_ℂ = 0 := by rw [← inner_conj_symm, F.orth m (by omega), map_zero]
  rw [rem, part_succ, hz]
  simp only [plane, inner_add_right, inner_smul_right, F.unit, F.units m (by omega),
    F.orth m (by omega), ho, Complex.ofReal_mul, zero_add, add_zero, mul_one, mul_zero]
  rw [add_comm]

private noncomputable def rotate (M : Mix p q (d ^ 2)) : Directions P m where
  u := F.plane M.j M.k
  f := F.f
  fix := F.plane_fix _ _
  fixed i hi := F.fixed i (by omega)
  unit := by rw [F.plane_inner, ← sq, ← sq, M.unit, Complex.ofReal_one]
  units i hi := F.units i (by omega)
  orth := F.plane_orth _ _
  ortho i hi j hj := F.ortho i (by omega) j (by omega)

private theorem split_rem (M : Mix p q (d ^ 2)) (x : Space n) :
    F.rem p x = (F.rotate M).rem q x + ⟪F.plane M.l M.s, x⟫_ℂ • F.plane M.l M.s := by
  have h₁ : (q : ℂ) * (M.j : ℂ) ^ 2 + (M.l : ℂ) ^ 2 = p := by exact_mod_cast M.diag₁
  have h₂ : (q : ℂ) * (M.k : ℂ) ^ 2 + (M.s : ℂ) ^ 2 = 1 := by exact_mod_cast M.diag₂
  have h₃ : (q : ℂ) * M.j * M.k + (M.l : ℂ) * M.s = 0 := by exact_mod_cast M.off
  let a := ⟪F.u, x⟫_ℂ
  let b := ⟪F.f m, x⟫_ℂ
  let c := (q : ℂ) * (M.j * a + M.k * b)
  let t := (M.l : ℂ) * a + M.s * b
  have hu : c * M.j + t * M.l = p * a := by
    unfold c t
    linear_combination a * h₁ + b * h₃
  have hw : c * M.k + t * M.s = b := by
    unfold c t
    linear_combination b * h₂ + a * h₃
  rw [rem, part_succ, rem]
  simp only [rotate, plane, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  change part F.f m x + b • F.f m + ((p : ℂ) * a) • F.u =
    part F.f m x + c • ((M.j : ℂ) • F.u + (M.k : ℂ) • F.f m) +
      t • ((M.l : ℂ) • F.u + (M.s : ℂ) • F.f m)
  calc
    _ = part F.f m x + (c * M.k + t * M.s) • F.f m + (c * M.j + t * M.l) • F.u := by rw [hw, hu]
    _ = _ := by module

/-- Replace two directions by one, recording the vector consumed by the step. -/
public theorem crossing (M : Mix p q (d ^ 2)) {k : ℕ}
    (h : ∀ G : Directions P m, Decomposes P d k (G.rem q)) :
    Decomposes P d (k + 1) (F.rem p) := by
  let v := F.plane M.l M.s
  let z := F.plane (p * M.c) M.t
  have hv : ⟪v, z⟫_ℂ = 1 := by
    unfold v z
    rw [F.plane_inner, M.dot, Complex.ofReal_one]
  refine prepend (v := v) (y := F.plane M.c M.t) (z := z)
    (F.plane_fix _ _) (F.plane_fix _ _) (F.plane_fix _ _) (F.split_rem M)
    (F.rem_plane _ _ _).symm ?_ (by rw [hv]; exact one_ne_zero) (h (F.rotate M))
  have hs : (F.rotate M).rem q z = F.rem p z - v := by
    have h' := F.split_rem M z
    rw [hv, one_smul] at h'
    exact eq_sub_of_add_eq h'.symm
  rw [hs]
  unfold z v
  rw [rem_plane]
  have hu : (p : ℂ) * M.c - p * ((p : ℂ) * M.c) + M.l = (d : ℂ) ^ 2 * M.c := by
    exact_mod_cast M.left
  have hw : (M.s : ℂ) = (d : ℂ) ^ 2 * M.t := by exact_mod_cast M.right
  simp only [plane, Complex.ofReal_mul]
  rw [smul_add ((d : ℂ) ^ 2), smul_smul ((d : ℂ) ^ 2), smul_smul ((d : ℂ) ^ 2), ← hu, ← hw]
  module

/-- The remaining angle x plus m whole directions is exactly the budget of
k steps. Each recursive call subtracts θ, including at exact boundaries. -/
public theorem decompose (a : Ramp d) (k : ℕ) {m : ℕ} (G : Directions P m) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ a.L) (hpos : 0 < k → 0 < x)
    (hbudget : (k : ℝ) * a.θ = x + m * a.L) :
    Decomposes P d k (G.rem (a.mass x)) := by
  induction k generalizing m x with
  | zero =>
    have hm : m = 0 := by
      by_contra! h
      have hm' : 0 < (m : ℝ) := by positivity
      norm_num at hbudget
      linarith [mul_pos hm' a.length_pos]
    subst m
    have hx0 : x = 0 := by simpa using hbudget.symm
    subst x
    exact ⟨fun _ => 0, by simp [rem, part, a.mass_zero], by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hbudget
    have hx0 := hpos (Nat.succ_pos _)
    by_cases h : x ≤ a.θ ∧ 0 < m
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.2.ne'
      obtain ⟨b, hb, hsmall, hq, hmix⟩ := a.cross hx0 h.1
      obtain ⟨M⟩ := mix_exists (a.mass_pos hx0 hx') hb hsmall a.quarter_lt hmix
      apply G.crossing M
      intro H
      rw [← hq]
      have hnew : 0 < a.L - (a.θ - x) := by linarith [a.short_lt]
      apply ih H hnew.le (by linarith [h.1]) (fun _ => hnew)
      rw [Nat.cast_succ] at hbudget
      linarith
    · have ht : a.θ ≤ x := by
        by_contra! hh
        have hm : m = 0 := Nat.eq_zero_of_not_pos fun hp => h ⟨hh.le, hp⟩
        rw [hm, Nat.cast_zero, zero_mul] at hbudget
        linarith [mul_nonneg (Nat.cast_nonneg k) a.pos.le]
      obtain ⟨hlt, he⟩ := a.single ht hx'
      apply G.within (a.mass_pos hx0 hx') hlt he
      apply ih G (sub_nonneg.mpr ht) (by linarith [a.pos]) _ (by linarith)
      intro hk
      by_contra! hh
      have hm : m = 0 := by
        have hle : x ≤ a.θ := by linarith
        exact Nat.eq_zero_of_not_pos fun hp => h ⟨hle, hp⟩
      rw [hm, Nat.cast_zero, zero_mul] at hbudget
      have hk' : 0 < (k : ℝ) := by positivity
      linarith [mul_pos hk' a.pos]

/-- An orthonormal basis of the range gives the initial state with all weights one. -/
public theorem initial (hP : IsStarProjection P)
    (hr : finrank ℂ (LinearMap.range P.toLinearMap) = m + 1) :
    ∃ G : Directions P m, G.rem 1 = P := by
  let S := LinearMap.range P.toLinearMap
  let b := (stdOrthonormalBasis ℂ S).reindex (finCongr hr)
  let f (k : ℕ) : Space n := if hk : k < m + 1 then ↑(b ⟨k, hk⟩) else 0
  have hf (i : ℕ) (hi : i < m + 1) : f i = ↑(b ⟨i, hi⟩) := by simp only [f, hi, dite_true]
  have hfix (i : ℕ) (hi : i < m + 1) : P (f i) = f i := by
    obtain ⟨y, hy⟩ := (b ⟨i, hi⟩).property
    rw [hf _ hi, ← hy]
    exact DFunLike.congr_fun hP.isIdempotentElem.eq y
  have hunit (i : ℕ) (hi : i < m + 1) : ⟪f i, f i⟫_ℂ = 1 := by
    rw [hf _ hi]
    exact inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (b.orthonormal.1 ⟨i, hi⟩)
  have horth (i : ℕ) (hi : i < m + 1) (j : ℕ) (hj : j < m + 1) (hne : i ≠ j) :
      ⟪f i, f j⟫_ℂ = 0 := by
    rw [hf _ hi, hf _ hj]
    exact b.orthonormal.inner_eq_zero (show (⟨i, hi⟩ : Fin (m + 1)) ≠ ⟨j, hj⟩ from
      fun h => hne (congrArg Fin.val h))
  let G : Directions P m :=
    ⟨f m, f, hfix m (by omega), fun i hi => hfix i (by omega),
      hunit m (by omega), fun i hi => hunit i (by omega),
      fun i hi => horth i (by omega) m (by omega) hi.ne,
      fun i hi j hj => horth i (by omega) j (by omega)⟩
  refine ⟨G, ?_⟩
  funext x
  let y : S := ⟨P x, x, rfl⟩
  have he := congrArg (fun z : S => (z : Space n)) (b.sum_repr y)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b.repr_apply_apply] at he
  change part f m x + ((↑(1 : ℝ) : ℂ) * ⟪f m, x⟫_ℂ) • f m = P x
  rw [Complex.ofReal_one, one_mul, ← part_succ, part, ← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsym : ⟪P (f i), x⟫_ℂ = ⟪f i, P x⟫_ℂ := hP.isSelfAdjoint.isSymmetric _ _
  rw [hfix i i.isLt] at hsym
  rw [hsym, hf _ i.isLt]
  rfl

end Directions
/-- The full decomposition of a projection of rank strictly between 0 and n. -/
public theorem decompose_projection {r : ℕ} (hP : IsStarProjection P)
    (hr : finrank ℂ (LinearMap.range P.toLinearMap) = r) (hr0 : 0 < r) (hrn : r < n) :
    Decomposes P (value r n) n P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
  obtain ⟨a, ha⟩ := Ramp.exists_of_rank hr0 hrn
  obtain ⟨F, hF⟩ := Directions.initial hP hr
  have h := Directions.decompose a n F a.length_pos.le le_rfl (fun _ => a.length_pos)
    (by rw [ha, Nat.cast_succ]; ring)
  rwa [a.mass_full, hF] at h

end Frame
end CramerConjecture
