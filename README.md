# Cramer's conjecture in Lean

A Lean 4 formalization of the operator-norm distance from a rank-$r$ orthogonal projection in $M_n(\mathbb C)$ to the nilpotent matrices.

$$
\nu_{r,n}=\frac{1}{2\cos\!\left(\frac{r\pi}{n+2r}\right)}.
$$

**In progress.** Lean verifies the [rank-one case](CramerConjecture/RankOne.lean) and the [full-rank case](CramerConjecture/TraceBound.lean). The [general statement](CramerConjecture/Distance.lean) remains to be proved in Lean.

## Papers

- [Gordon W. MacDonald, Theorem 1](https://doi.org/10.4153/CJM-1995-043-3)
- [Zachary Cramer, Conjecture 5.1](https://arxiv.org/pdf/1907.09635#page=16)
- [Michiya Mori, Theorem 4](https://arxiv.org/pdf/2307.04463#page=3)
- [Masaki Izumi and Michiya Mori, Theorem 3](https://arxiv.org/pdf/2406.09234#page=2)

## Build

```sh
lake exe cache get
lake build
```
