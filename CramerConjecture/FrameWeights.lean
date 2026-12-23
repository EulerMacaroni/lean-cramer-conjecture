module

public import CramerConjecture.Distance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Scalar weights for the frame construction

Use the angles of Izumi and Mori, Lemma 22, in reverse. A direction starts
with angle L = π - 2θ and is exhausted at zero. Each step consumes θ.
If the angle left is smaller than θ, the balance comes from a fresh direction.
-/

open Real

namespace CramerConjecture
namespace Frame

/-- The parameters of a proper nonzero projection. -/
public structure Ramp (d : ℝ) where
  θ : ℝ
  pos : 0 < θ
  short : θ < π - 2 * θ
  dist : d = (2 * cos θ)⁻¹

namespace Ramp

variable {d : ℝ} (a : Ramp d)

@[expose] public noncomputable def L : ℝ := π - 2 * a.θ

public theorem short_lt : a.θ < a.L := a.short

public theorem length_pos : 0 < a.L := a.pos.trans a.short_lt

public theorem cos_pos : 0 < cos a.θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, a.pos], by linarith [a.short, pi_pos]⟩

include a in
public theorem dist_pos : 0 < d := by
  rw [a.dist]
  exact inv_pos.mpr (mul_pos two_pos a.cos_pos)

include a in
public theorem quarter_lt : 1 / 4 < d ^ 2 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (show a.θ ≤ π by linarith [a.short, pi_pos]) a.pos
  rw [cos_zero] at h
  have ht : 1 / 2 < d := by
    rw [a.dist, ← one_div]
    exact one_div_lt_one_div_of_lt (mul_pos two_pos a.cos_pos) (by linarith)
  nlinarith

@[expose] public noncomputable def mass (x : ℝ) : ℝ :=
  sin x / (2 * cos a.θ * sin (x + a.θ))

private theorem sin_pos {x : ℝ} (hx : 0 < x) (hx' : x ≤ a.L) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx (by unfold L at hx'; linarith [a.pos])

private theorem denom_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ a.L) :
    0 < sin (x + a.θ) :=
  sin_pos_of_pos_of_lt_pi (by linarith [a.pos]) (by unfold L at hx'; linarith [a.pos])

public theorem mass_zero : a.mass 0 = 0 := by simp [mass]

public theorem mass_pos {x : ℝ} (hx : 0 < x) (hx' : x ≤ a.L) : 0 < a.mass x :=
  div_pos (a.sin_pos hx hx') (mul_pos (mul_pos two_pos a.cos_pos) (a.denom_pos hx.le hx'))

private theorem complement {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ a.L) :
    1 - a.mass x = a.mass (a.L - x) := by
  have hc := a.cos_pos
  have hs := a.denom_pos hx hx'
  have h : sin (x + 2 * a.θ) + sin x = 2 * cos a.θ * sin (x + a.θ) := by
    rw [sin_add_sin, show (x + 2 * a.θ + x) / 2 = x + a.θ by ring,
      show (x + 2 * a.θ - x) / 2 = a.θ by ring]
    ring
  unfold mass L
  rw [show π - 2 * a.θ - x + a.θ = π - (x + a.θ) by ring, sin_pi_sub,
    show π - 2 * a.θ - x = π - (x + 2 * a.θ) by ring, sin_pi_sub,
    one_sub_div (by positivity)]
  congr 1
  linarith

public theorem mass_full : a.mass a.L = 1 := by
  simpa [a.mass_zero] using (a.complement (le_refl 0) a.length_pos.le).symm

private theorem increasing {x y : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ a.L) :
    a.mass x < a.mass y := by
  have hs := a.sin_pos (sub_pos.mpr h) (by linarith : y - x ≤ a.L)
  have ht := a.sin_pos a.pos a.short_lt.le
  have hc := a.cos_pos
  rw [mass, mass, div_lt_div_iff₀
    (mul_pos (mul_pos two_pos hc) (a.denom_pos hx (h.le.trans hy)))
    (mul_pos (mul_pos two_pos hc) (a.denom_pos (hx.trans h.le) hy))]
  have he := mul_pos (mul_pos (mul_pos two_pos hc) ht) hs
  rw [sin_sub] at he
  rw [sin_add, sin_add]
  linarith

/-- If a step stays within one direction, this is the rank-one recurrence. -/
public theorem single {x : ℝ} (h : a.θ ≤ x) (hx : x ≤ a.L) :
    a.mass (x - a.θ) < a.mass x ∧ a.mass x * (1 - a.mass (x - a.θ)) = d ^ 2 := by
  have hx0 := a.pos.trans_le h
  refine ⟨a.increasing (by linarith) (by linarith [a.pos]) hx, ?_⟩
  rw [a.complement (by linarith) (by linarith [a.pos])]
  have hc := a.cos_pos
  have hs := a.sin_pos hx0 hx
  have ht := a.denom_pos hx0.le hx
  unfold mass L
  rw [show π - 2 * a.θ - (x - a.θ) + a.θ = π - x by ring, sin_pi_sub,
    show π - 2 * a.θ - (x - a.θ) = π - (x + a.θ) by ring, sin_pi_sub, congrArg (fun x : ℝ => x ^ 2) a.dist]
  field_simp

private theorem gap {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ a.L) :
    d ^ 2 - a.mass x = d ^ 2 * sin (a.θ - x) / sin (x + a.θ) := by
  have hc := a.cos_pos
  have hs := a.denom_pos hx hx'
  rw [congrArg (fun x : ℝ => x ^ 2) a.dist, mass]
  field_simp
  rw [sin_add, sin_sub]
  ring

/-- When a step straddles two directions, p is the old remainder and b
the amount drawn from the new direction. The last equality makes d²
an eigenvalue of the two-dimensional corner product. -/
public theorem cross {x : ℝ} (hx : 0 < x) (h : x ≤ a.θ) :
    ∃ b : ℝ, 0 ≤ b ∧ a.mass x + b < 1 ∧
      a.mass (a.L - (a.θ - x)) = 1 - b ∧
      (d ^ 2 - a.mass x) * (d ^ 2 - b) = d ^ 2 * a.mass x * b := by
  have hx' := h.trans a.short_lt.le
  have he : 0 ≤ a.θ - x := by linarith
  have he' : a.θ - x ≤ a.L := by linarith [a.short_lt]
  refine ⟨a.mass (a.θ - x), ?_, ?_, (a.complement he he').symm, ?_⟩
  · rcases he.eq_or_lt with hz | hp
    · rw [← hz, a.mass_zero]
    exact (a.mass_pos hp he').le
  · have hlt := a.increasing he (show a.θ - x < a.L - x by linarith [a.short_lt]) (by linarith)
    rw [← a.complement hx.le hx'] at hlt
    linarith
  · rw [a.gap hx.le hx', a.gap he he', sub_sub_cancel, congrArg (fun x : ℝ => x ^ 2) a.dist]
    unfold mass
    ring

/-- Choose the angular step so that n steps consume exactly r directions. -/
public theorem exists_of_rank {r n : ℕ} (hr : 0 < r) (hn : r < n) :
    ∃ a : Ramp (value r n), (n : ℝ) * a.θ = r * a.L := by
  let t := (r : ℝ) * π / (n + 2 * (r : ℝ))
  have hp : 0 < t := by unfold t; positivity
  have he : (n + 2 * (r : ℝ)) * t = r * π := by unfold t; field_simp
  have hlt : t < π - 2 * t := by
    have h : (r : ℝ) < n := by exact_mod_cast hn
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg r)
    linarith [mul_lt_mul_of_pos_right h hp]
  refine ⟨⟨t, hp, hlt, rfl⟩, ?_⟩
  change (n : ℝ) * t = r * (π - 2 * t)
  linarith

end Ramp
/-- In a crossing step, the old remainder diag(p,1) is the sum of the outer
product of (l,s) and q times that of the new unit direction (j,k).
The final three equations certify the corner witness (c,t). -/
public structure Mix (p q D : ℝ) where
  l : ℝ
  s : ℝ
  j : ℝ
  k : ℝ
  c : ℝ
  t : ℝ
  unit : j ^ 2 + k ^ 2 = 1
  diag₁ : q * j ^ 2 + l ^ 2 = p
  diag₂ : q * k ^ 2 + s ^ 2 = 1
  off : q * j * k + l * s = 0
  dot : l * (p * c) + s * t = 1
  left : p * c - p * (p * c) + l = D * c
  right : s = D * t

public theorem mix_exists {p b D : ℝ} (hp : 0 < p) (hb : 0 ≤ b) (hs : p + b < 1)
    (hd : 1 / 4 < D) (he : (D - p) * (D - b) = D * p * b) :
    Nonempty (Mix p (1 - b) D) := by
  have hn : 0 < 1 - p := by linarith
  have hq : 0 < 1 - b := by linarith
  have hD : 0 < D := by linarith
  have hg : 0 < D - p * (1 - p) := by nlinarith [sq_nonneg (p - 1 / 2)]
  let s := √(b / (1 - p))
  let a := √(1 - s ^ 2)
  have hss : s ^ 2 = b / (1 - p) := Real.sq_sqrt (by positivity)
  have hb' : s ^ 2 * (1 - p) = b := by rw [hss, div_mul_cancel₀ _ hn.ne']
  have haa : a ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by
    rw [hss, sub_nonneg, div_le_iff₀ hn]; linarith)
  let l := √p * a
  have hll : l ^ 2 = p * (1 - s ^ 2) := by rw [show l = √p * a from rfl, mul_pow,
    Real.sq_sqrt hp.le, haa]
  refine ⟨⟨l, s, -√p * s / √(1 - b), a / √(1 - b), l / (D - p * (1 - p)), s / D,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [div_pow, div_pow, Real.sq_sqrt hq.le, mul_pow, neg_sq, Real.sq_sqrt hp.le,
      haa, ← add_div, div_eq_iff hq.ne']
    linarith
  · rw [div_pow, Real.sq_sqrt hq.le, mul_pow, neg_sq, Real.sq_sqrt hp.le, hll]
    field_simp
    ring
  · rw [div_pow, Real.sq_sqrt hq.le, haa]
    field_simp
    ring
  · unfold l
    rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt hq.le, mul_div_cancel₀ _ hq.ne']
    ring
  · field_simp
    linear_combination -he + D * p * hll + (D * (1 + p) - p) * hb'
  · field_simp
    ring
  · rw [mul_div_cancel₀ _ hD.ne']

end Frame
end CramerConjecture
