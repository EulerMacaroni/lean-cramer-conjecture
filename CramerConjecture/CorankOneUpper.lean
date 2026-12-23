module

public import CramerConjecture.CorankOneWeights
public import CramerConjecture.PartialSums
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# An optimal nilpotent for a projection of corank one

Use the partial sums x₀ = 0, …, xₙ = u of a unit vector spanning the kernel.
For T = tₖ and D = d², prescribe N on the basis vectors wₖ = xₖ₊₁ - T xₖ by
N wₖ = (D - 1) T xₖ. The recurrence gives
(P - N) wₖ = xₖ₊₁ - DT xₖ - (1 - DT) u.
The Gram matrices of these vectors and of w differ by a factor of D.
-/

open Module
open scoped InnerProductSpace

namespace CramerConjecture

variable {n : ℕ} {d : ℝ}

private theorem difference_basis (x : ℕ → Space n) (hz : x 0 = 0)
    (b : Basis (Fin n) ℂ (Space n)) (hb : ∀ i, b i = x (i.val + 1)) (t : ℕ → ℝ) :
    ∃ w : Basis (Fin n) ℂ (Space n),
      ∀ i, w i = x (i.val + 1) - (t i.val : ℂ) • x i.val := by
  let f (i : Fin n) := x (i.val + 1) - (t i.val : ℂ) • x i.val
  let S := Submodule.span ℂ (Set.range f)
  have mem (k : ℕ) (hk : k ≤ n) : x k ∈ S := by
    induction k with
    | zero => rw [hz]; exact S.zero_mem
    | succ k ih =>
      have hf : x (k + 1) - (t k : ℂ) • x k ∈ S :=
        Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      simpa only [sub_add_cancel] using S.add_mem hf (S.smul_mem (t k : ℂ) (ih (by omega)))
  have hspan : ⊤ ≤ S := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hb]
    exact mem _ i.isLt
  refine ⟨basisOfTopLeSpanOfCardEqFinrank f hspan (by simp [Space]), ?_⟩
  intro i
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

private theorem weight_complement (a : CorankOneWeights n d) (k : ℕ) (hk : k < n) :
    (a.s (k + 1) : ℂ) = 1 - (d : ℂ) ^ 2 * a.t k + a.t k * (a.s k : ℂ) := by
  have h : a.s (k + 1) = 1 - d ^ 2 * a.t k + a.t k * a.s k := by
    linear_combination a.step k hk + a.scale k hk
  exact_mod_cast h

public theorem exists_corank_one_approximant (a : CorankOneWeights n d)
    (P : Space n →L[ℂ] Space n) (u : Space n) (hu : ‖u‖ = 1)
    (hP : ∀ z, P z = z - ⟪u, z⟫_ℂ • u) :
    ∃ N : Space n →L[ℂ] Space n, IsNilpotent N ∧ ∀ z, ‖(P - N) z‖ = d * ‖z‖ := by
  obtain ⟨x, b, hz, hend, hb, hip⟩ := adapted_basis a.zero a.last a.increasing hu
  obtain ⟨w, hw⟩ := difference_basis x hz b hb a.t
  let c (k : ℕ) : ℂ := ((d : ℂ) ^ 2 - 1) * a.t k
  let N := (w.constr ℂ fun i => c i.val • x i.val).toContinuousLinearMap
  have hN (i : Fin n) : N (w i) = c i.val • x i.val := by simp [N]
  refine ⟨N, nilpotent_of_difference_basis x hz b hb N (fun k => a.t k) c ?_, ?_⟩
  · intro i
    rw [← hw, hN]
  have hleft (k : ℕ) (hk : k ≤ n) : ⟪x k, u⟫_ℂ = (a.s k : ℂ) := by
    rw [← hend, hip k n hk le_rfl]
  have hright (k : ℕ) (hk : k ≤ n) : ⟪u, x k⟫_ℂ = (a.s k : ℂ) := by
    rw [← inner_conj_symm, hleft k hk, Complex.conj_ofReal]
  have hdiff (i : Fin n) : (P - N) (w i) = x (i.val + 1) -
      ((d : ℂ) ^ 2 * a.t i.val) • x i.val - (1 - (d : ℂ) ^ 2 * a.t i.val) • u := by
    change P (w i) - N (w i) = _
    rw [hP, hN, hw, inner_sub_right, inner_smul_right, hright _ i.isLt, hright _ i.isLt.le,
      weight_complement a i.val i.isLt]
    unfold c
    module
  apply norm_eq_of_gram w _ a.pos.le
  intro i j hij
  have hstep : (a.s (j.val + 1) : ℂ) =
      1 - (d : ℂ) ^ 2 + (d : ℂ) ^ 2 * a.t j.val * a.s j.val := by
    exact_mod_cast a.step j.val j.isLt
  rw [hdiff, hdiff, hw, hw]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    map_mul, map_sub, map_one, map_pow, Complex.conj_ofReal, inner_self_eq_one_of_norm_eq_one hu,
    hleft _ i.isLt, hleft _ i.isLt.le, hright _ j.isLt, hright _ j.isLt.le,
    hip _ _ hij j.isLt.le, hip _ _ (Nat.succ_le_succ hij) j.isLt,
    hip _ _ (Nat.le_succ_of_le hij) j.isLt]
  rw [weight_complement a i.val i.isLt, hstep]
  ring

end CramerConjecture
