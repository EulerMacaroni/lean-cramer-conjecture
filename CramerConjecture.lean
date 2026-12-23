module

public import CramerConjecture.CorankOne
public import CramerConjecture.DeterminantAngle
public import CramerConjecture.DeterminantStep
public import CramerConjecture.Distance
public import CramerConjecture.GeneralLower
public import CramerConjecture.GeneralUpper
public import CramerConjecture.NilpotentFlag
public import CramerConjecture.PositiveChain
public import CramerConjecture.RankOneBound
public import CramerConjecture.RankOne
public import CramerConjecture.RankTwo
public import CramerConjecture.TraceBound

namespace CramerConjecture

/-- Cramer's formula for all nonzero orthogonal projections through dimension four. -/
public theorem distance_eq_value_of_dim_le_four {n : ℕ} {P : Mat n} (hn : n ≤ 4)
    (hP : IsStarProjection P) (hr : 0 < P.rank) : distance P = value P.rank n := by
  have hmax : P.rank ≤ n := by simpa using P.rank_le_card_width
  by_cases hfull : P.rank = n
  · exact distance_eq_value_of_full_rank hP hfull (by omega)
  by_cases hone : P.rank = 1
  · rw [hone]
    exact distance_eq_value_of_rank_one hP hone
  by_cases hcorank : P.rank = n - 1
  · rw [hcorank]
    exact distance_eq_value_of_corank_one (by omega) hP hcorank
  have hd : n = 4 := by omega
  subst n
  have htwo : P.rank = 2 := by omega
  rw [htwo]
  exact distance_eq_value_of_rank_two_four hP htwo

end CramerConjecture
