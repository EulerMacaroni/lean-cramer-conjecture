module

public import CramerConjecture.RankOneBound
import CramerConjecture.PartialSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MacDonald's rank-one theorem

Choose a unit vector u spanning the range of P and a basis of partial sums
x₁, …, xₙ = u with ⟪xᵢ, xⱼ⟫ = sᵢ for i ≤ j. The weights sᵢ come from
the lower bound. Set x₀ = 0 and N xᵢ = sᵢ xᵢ₋₁. The recurrence for the
weights gives ⟪(P - N)xᵢ, (P - N)xⱼ⟫ = d² ⟪xᵢ, xⱼ⟫, where d = value 1 n.
-/

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace CramerConjecture

variable {n : ℕ}

private theorem exists_rank_one_approximant (hn : 0 < n) (P : Space n →L[ℂ] Space n)
    (u : Space n) (hu : ‖u‖ = 1) (hproj : ∀ z, P z = ⟪u, z⟫_ℂ • u) :
    ∃ N : Space n →L[ℂ] Space n, IsNilpotent N ∧
      ∀ z, ‖(P - N) z‖ = value 1 n * ‖z‖ := by
  obtain ⟨s, hzero, hlast, hstep⟩ := exists_rank_one_weights hn
  obtain ⟨x, b, hx, hend, hb, hip⟩ :=
    adapted_basis hzero hlast (fun k hk => (hstep k hk).2.2.1) hu
  let N := (b.constr ℂ fun i => (s (i.val + 1) : ℂ) • x i.val).toContinuousLinearMap
  have hN (i : Fin n) : N (b i) = (s (i.val + 1) : ℂ) • x i.val := by
    simp [N]
  refine ⟨N, nilpotent_of_difference_basis x hx b hb N 0 (fun k => s (k + 1)) ?_, ?_⟩
  · intro i
    simpa only [Pi.zero_apply, zero_smul, sub_zero, hb] using hN i
  have hleft (k : ℕ) (hk : k ≤ n) : ⟪x k, u⟫_ℂ = (s k : ℂ) := by
    rw [← hend, hip k n hk le_rfl]
  have hright (k : ℕ) (hk : k ≤ n) : ⟪u, x k⟫_ℂ = (s k : ℂ) := by
    rw [← inner_conj_symm, hleft k hk, Complex.conj_ofReal]
  have hdiff (i : Fin n) :
      (P - N) (b i) = (s (i.val + 1) : ℂ) • (u - x i.val) := by
    change P (b i) - N (b i) = _
    rw [hN, hproj, hb, hright _ i.isLt, smul_sub]
  apply norm_eq_of_gram b _ (by linarith [half_lt_value_one hn])
  intro i j hij
  have htail : ⟪u - x i.val, u - x j.val⟫_ℂ = 1 - (s j.val : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_one_of_norm_eq_one hu,
      hright _ j.isLt.le, hleft _ i.isLt.le, hip _ _ hij j.isLt.le, sub_self, sub_zero]
  have heq : (1 - (s j.val : ℂ)) * s (j.val + 1) = (value 1 n : ℂ) ^ 2 := by
    exact_mod_cast (hstep j.val j.isLt).2.2.2
  rw [hdiff, hdiff, inner_smul_left, inner_smul_right, Complex.conj_ofReal, htail,
    hb, hb, hip _ _ (Nat.succ_le_succ hij) j.isLt, ← heq]
  ring

/-- For a rank-one projection there is a nilpotent whose error scales every Euclidean
length by the same factor. -/
public theorem exists_nilpotent_of_rank_one_projection {P : Mat n} (hP : IsStarProjection P)
    (hr : P.rank = 1) :
    ∃ N : Mat n, IsNilpotent N ∧ ∀ z : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (P - N) z‖ = value 1 n * ‖z‖ := by
  have hpos : 0 < P.rank := by omega
  have hn : 0 < n := by simpa using hpos.trans_le P.rank_le_card_width
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  obtain ⟨u, hu, h⟩ := rank_one_vector hP hr
  obtain ⟨N, hN, hnorm⟩ := exists_rank_one_approximant hn (e P) u hu h
  refine ⟨e.symm N, hN.map e.symm, fun z => ?_⟩
  change ‖e (P - e.symm N) z‖ = _
  rw [map_sub, e.apply_symm_apply, hnorm]

/-- MacDonald's rank-one distance formula (1995, Theorem 1). -/
public theorem distance_eq_value_of_rank_one {P : Mat n} (hP : IsStarProjection P)
    (hr : P.rank = 1) : distance P = value 1 n := by
  obtain ⟨N, hN, hnorm⟩ := exists_nilpotent_of_rank_one_projection hP hr
  have hpos : 0 < P.rank := by omega
  have hn : 0 < n := by simpa using hpos.trans_le P.rank_le_card_width
  refine le_antisymm ((distance_le P hN).trans ?_) (value_one_le_distance hP hpos)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ (by linarith [half_lt_value_one hn])
    fun z => (hnorm z).le

/-- Rank one minimizes the distance among nonzero orthogonal projections. -/
public theorem rank_one_minimizes {P Q : Mat n} (hP : IsStarProjection P) (hr : P.rank = 1)
    (hQ : IsStarProjection Q) (hq : 0 < Q.rank) : distance P ≤ distance Q := by
  rw [distance_eq_value_of_rank_one hP hr]
  exact value_one_le_distance hQ hq

end CramerConjecture
