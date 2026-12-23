module

public import CramerConjecture.PartialSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Completing a frame to a nilpotent approximant

A frame for the projection gives a flag by extending its analysis isometry.
We build a triangular basis from vectors witnessing the singular value d
of each corner. Their images under the error have the same Gram matrix up
to the scalar d². No general triangular completion theorem is needed.
-/

open Module Submodule
open scoped InnerProductSpace

namespace CramerConjecture
namespace Frame

variable {n : ℕ} {P : Space n →L[ℂ] Space n} {d : ℝ}

/-- Sum of the first k rank-one operators. -/
@[expose] public noncomputable def part (v : ℕ → Space n) (k : ℕ) (x : Space n) :=
  ∑ i ∈ Finset.range k, ⟪v i, x⟫_ℂ • v i

public theorem part_succ (v : ℕ → Space n) (k : ℕ) (x : Space n) :
    part v (k + 1) x = part v k x + ⟪v k, x⟫_ℂ • v k := Finset.sum_range_succ _ _

/-- A decomposition of R into m rank-one terms with witnesses for each step.
At the start of a step let S be the remainder and S' the next remainder.
The equations are z = S y and (I - S') z = d² y. -/
@[expose] public def Decomposes (P : Space n →L[ℂ] Space n) (d : ℝ) (m : ℕ)
    (R : Space n → Space n) : Prop :=
  ∃ v : ℕ → Space n, (∀ x, part v m x = R x) ∧ ∀ i < m,
    P (v i) = v i ∧ ∃ y z, P y = y ∧ P z = z ∧
      z = R y - part v i y ∧ z - (R z - part v (i + 1) z) = (d : ℂ) ^ 2 • y ∧
      ⟪v i, z⟫_ℂ ≠ 0

/-- Extend the analysis isometry on the range of P, so the frame is the
projection of an orthonormal basis in the ambient space. -/
private theorem dilate (hP : IsStarProjection P) (v : ℕ → Space n)
    (hv : ∀ i < n, P (v i) = v i) (hs : ∀ x, part v n x = P x) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (Space n), ∀ i : Fin n, P (b i) = v i := by
  let S := LinearMap.range P.toLinearMap
  have hfix (x : S) : P x.val = x.val := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact DFunLike.congr_fun hP.isIdempotentElem.eq y
  let f : S →ₗ[ℂ] Space n :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin n => ⟪v i, x.val⟫_ℂ)
      map_add' := by intro x y; ext i; simp [inner_add_right]
      map_smul' := by intro c x; ext i; simp [inner_smul_right] }
  have hf (x : S) : ‖f x‖ = ‖x‖ := by
    have he : ⟪f x, f x⟫_ℂ = ⟪x.val, part v n x.val⟫_ℂ := by
      rw [PiLp.inner_apply, part, ← Fin.sum_univ_eq_sum_range, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, ← inner_conj_symm x.val (v i)]
      rfl
    rw [hs, hfix, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_pow]
    exact he
  let L : S →ₗᵢ[ℂ] Space n := ⟨f, hf⟩
  let U := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective)
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).map U.symm
  refine ⟨b, fun i => ?_⟩
  have he (x : Space n) : ⟪P (b i), x⟫_ℂ = ⟪v i, x⟫_ℂ := by
    have h : ⟪P (b i), x⟫_ℂ = ⟪b i, P x⟫_ℂ := hP.isSelfAdjoint.isSymmetric _ _
    let y : S := ⟨P x, x, rfl⟩
    have hy : U (P x) = L y := L.extend_apply y
    rw [h, ← U.inner_map_map, hy]
    unfold b
    rw [OrthonormalBasis.map_apply, U.apply_symm_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    change ⟪v i, P x⟫_ℂ = _
    exact (hP.isSelfAdjoint.isSymmetric (v i) x).symm.trans
      (congrArg (fun u => ⟪u, x⟫_ℂ) (hv i i.isLt))
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, he, sub_self]

private theorem mem_part {e : ℕ → Space n} {S : Submodule ℂ (Space n)} {k : ℕ}
    (he : ∀ j < k, e j ∈ S) (x : Space n) : part e k x ∈ S :=
  S.sum_mem fun j hj => S.smul_mem _ (he j (Finset.mem_range.mp hj))

/-- Nonzero diagonal entries give a basis. The same induction works inside
any subspace containing the corresponding initial segment. -/
private theorem triangular {e : ℕ → Space n} {z : Fin n → Space n}
    (hne : ∀ i : Fin n, ⟪e i, z i⟫_ℂ ≠ 0) (S : Submodule ℂ (Space n)) (k : ℕ)
    (hk : k ≤ n) (hx : ∀ i : Fin n, i.val < k → part e (i.val + 1) (z i) ∈ S) :
    ∀ j < k, e j ∈ S := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (by omega) (fun i hi => hx i (by omega))
    intro j hj
    by_cases h : j = k
    · subst j
      let i : Fin n := ⟨k, hk⟩
      have hm := hx i (by simp [i])
      rw [part_succ] at hm
      exact (S.smul_mem_iff (hne i)).mp
        (by simpa only [i, add_sub_cancel_left] using S.sub_mem hm (mem_part hp (z i)))
    exact hp j (by omega)

private theorem basis_and_map (e : ℕ → Space n) (he : ∀ S : Submodule ℂ (Space n),
    (∀ j < n, e j ∈ S) → ⊤ ≤ S) (z a : Fin n → Space n)
    (hne : ∀ i : Fin n, ⟪e i, z i⟫_ℂ ≠ 0) :
    ∃ (b : Basis (Fin n) ℂ (Space n)) (N : Space n →L[ℂ] Space n),
      IsNilpotent N ∧ (∀ i, b i = part e (i.val + 1) (z i)) ∧
      ∀ i, N (b i) = part e i.val (a i) := by
  let x (i : Fin n) := part e (i.val + 1) (z i)
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range x) :=
    he _ (triangular hne _ n le_rfl fun i _ => Submodule.subset_span ⟨i, rfl⟩)
  let b := basisOfTopLeSpanOfCardEqFinrank x hs (by simp [Space])
  have hb (i : Fin n) : b i = x i := by simp [b]
  let N := (b.constr ℂ fun i => part e i.val (a i)).toContinuousLinearMap
  have hN (i : Fin n) : N (b i) = part e i.val (a i) := by simp [N]
  refine ⟨b, N, ⟨n, ?_⟩, hb, hN⟩
  have kill (k : ℕ) (hk : k ≤ n) : ∀ j < k, e j ∈ LinearMap.ker (N ^ k).toLinearMap := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply triangular hne _ _ hk
      intro i hi
      change (N ^ (k + 1)) (x i) = 0
      rw [pow_succ, ← hb]
      change (N ^ k) (N (b i)) = 0
      rw [hN]
      exact mem_part (fun j hj => ih (by omega) j (by omega)) _
  exact ContinuousLinearMap.ext fun x => he _ (kill n le_rfl) (Submodule.mem_top : x ∈ ⊤)

/-- A prefix is orthogonal to the part left after a longer prefix. -/
private theorem prefix_orth {e : ℕ → Space n}
    (he : ∀ i < n, ∀ j < n, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0)
    {k l : ℕ} (h : k ≤ l) (hl : l ≤ n) (x y : Space n) :
    ⟪part e k x, y - part e l y⟫_ℂ = 0 := by
  unfold part
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := (Finset.mem_range.mp hi).trans_le h
  have aux : ⟪e i, ∑ j ∈ Finset.range l, ⟪e j, y⟫_ℂ • e j⟫_ℂ = ⟪e i, y⟫_ℂ := by
    rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi')]
    · rw [inner_smul_right, he i (by omega) i (by omega), ite_eq_left rfl, mul_one]
    · intro j hj hne
      simp [inner_smul_right, he i (by omega) j ((Finset.mem_range.mp hj).trans_le hl), Ne.symm hne]
  rw [inner_smul_left, inner_sub_right, aux, sub_self, mul_zero]

/-- The witnesses give a nilpotent whose error scales all lengths by d. -/
public theorem complete (hP : IsStarProjection P) (hd : 0 ≤ d)
    (h : Decomposes P d n P) :
    ∃ N : Space n →L[ℂ] Space n, IsNilpotent N ∧ ∀ x, ‖(P - N) x‖ = d * ‖x‖ := by
  obtain ⟨v, hs, hv⟩ := h
  obtain ⟨u, hu⟩ := dilate hP v (fun i hi => (hv i hi).1) hs
  let e (k : ℕ) : Space n := if hk : k < n then u ⟨k, hk⟩ else 0
  have he (i : ℕ) (hi : i < n) : e i = u ⟨i, hi⟩ := by simp [e, hi]
  have horth (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := by
    rw [he i hi, he j hj]
    split
    · subst j; exact inner_self_eq_one_of_norm_eq_one (u.orthonormal.1 _)
    · rename_i hij
      exact u.orthonormal.inner_eq_zero (fun h => hij (congrArg Fin.val h))
  have hspan (S : Submodule ℂ (Space n)) (hm : ∀ j < n, e j ∈ S) : ⊤ ≤ S := by
    rw [← u.toBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have ht := hm i i.isLt
    rw [he _ i.isLt] at ht
    exact ht
  have hip (i : ℕ) (hi : i < n) {x : Space n} (hx : P x = x) :
      ⟪e i, x⟫_ℂ = ⟪v i, x⟫_ℂ := by
    have hsym : ⟪P (e i), x⟫_ℂ = ⟪e i, P x⟫_ℂ := hP.isSelfAdjoint.isSymmetric _ _
    rw [hx, he _ hi, hu] at hsym
    rw [he _ hi]
    exact hsym.symm
  have hp (i : ℕ) (hi : i ≤ n) {x : Space n} (hx : P x = x) :
      P (part e i x) = part v i x := by
    rw [part, part, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_range.mp hj).trans_le hi
    rw [map_smul, hip j hj' hx, he _ hj', hu]
  choose y z hy hz hzy hstep hne using fun i : Fin n => (hv i i.isLt).2
  let a (i : Fin n) := P (part e (i.val + 1) (z i))
  obtain ⟨b, N, hn, hb, hN⟩ := basis_and_map e hspan z a fun i => by
    rw [hip _ i.isLt (hz i)]
    exact hne i
  refine ⟨N, hn, norm_eq_of_gram b _ hd ?_⟩
  have ha (i : Fin n) : a i = (d : ℂ) ^ 2 • y i := by
    have h := hstep i
    rw [hz i, sub_sub_cancel] at h
    exact (hp _ i.isLt (hz i)).trans h
  have herr (i : Fin n) : (P - N) (b i) = a i - part e i.val (a i) := by
    change P (b i) - N (b i) = _
    rw [hN, hb]
  have hproj (i : Fin n) : P ((P - N) (b i)) = (d : ℂ) ^ 2 • z i := by
    rw [herr, ha, map_sub, map_smul, hzy, smul_sub]
    have hlin (c : ℂ) : part e i.val (c • y i) = c • part e i.val (y i) := by
      simp [part, Finset.smul_sum, inner_smul_right, smul_smul]
    rw [hlin, map_smul, hp _ i.isLt.le (hy i)]
  intro i j hij
  have hor := prefix_orth horth hij j.isLt.le (a i) (a j)
  rw [← herr j] at hor
  have hs' : ⟪a i, (P - N) (b j)⟫_ℂ = ⟪b i, P ((P - N) (b j))⟫_ℂ := by
    rw [hb i]
    exact hP.isSelfAdjoint.isSymmetric _ _
  have hzz : ⟪b i, z j⟫_ℂ = ⟪b i, b j⟫_ℂ := by
    rw [hb, hb, ← sub_eq_zero, ← inner_sub_right]
    exact prefix_orth horth (Nat.succ_le_succ hij) j.isLt _ _
  rw [herr i, inner_sub_left, hor, sub_zero, hs', hproj, inner_smul_right, hzz]

/-- Add the next vector and its two witnesses to a decomposition of the remainder. -/
public theorem prepend {R S : Space n → Space n} {m : ℕ} {v y z : Space n}
    (hv : P v = v) (hy : P y = y) (hz : P z = z)
    (hs : ∀ x, R x = S x + ⟪v, x⟫_ℂ • v) (hzy : z = R y)
    (he : z - S z = (d : ℂ) ^ 2 • y) (hne : ⟪v, z⟫_ℂ ≠ 0)
    (ht : Decomposes P d m S) : Decomposes P d (m + 1) R := by
  obtain ⟨w, hw, h⟩ := ht
  let u : ℕ → Space n := fun k => Nat.casesOn k v w
  have hu (k : ℕ) (x : Space n) : part u (k + 1) x = part w k x + ⟪v, x⟫_ℂ • v := by
    rw [part, Finset.sum_range_succ']
    rfl
  have hrem (k : ℕ) (x : Space n) : R x - part u (k + 1) x = S x - part w k x := by
    rw [hu, hs, add_sub_add_right_eq_sub]
  refine ⟨u, fun x => by rw [hu, hw, hs], ?_⟩
  rintro (_ | i) hi
  · refine ⟨hv, y, z, hy, hz, ?_, ?_, hne⟩
    · simp [part, hzy]
    · rw [hrem]; simpa [part] using he
  · obtain ⟨hv', a, b, ha, hb, hba, he', hne'⟩ := h i (by omega)
    exact ⟨hv', a, b, ha, hb, by rw [hrem, hba], by rw [hrem, he'], hne'⟩

end Frame
end CramerConjecture
