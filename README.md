# Cramer's conjecture in Lean

A Lean 4 formalization of the operator-norm distance from a rank-$r$ orthogonal projection in $M_n(\mathbb C)$ to the nilpotent matrices.

$$
\nu_{r,n}=\frac{1}{2\cos\!\left(\frac{r\pi}{n+2r}\right)}.
$$

**In progress.** Lean verifies [rank one](CramerConjecture/RankOne.lean), [rank $n-1$](CramerConjecture/CorankOne.lean), [full rank](CramerConjecture/TraceBound.lean), and [rank two in dimension four](CramerConjecture/RankTwo.lean). This covers [all positive ranks through dimension four](CramerConjecture.lean).

For [arbitrary rank](CramerConjecture/Distance.lean), Lean reduces the lower bound to an inequality for [chains of positive matrices](CramerConjecture/PositiveChain.lean) using [projection flags](CramerConjecture/NilpotentFlag.lean). The general formula remains to be proved in Lean.

## Papers

- [Gordon W. MacDonald, Theorem 1](https://doi.org/10.4153/CJM-1995-043-3)
- [Zachary Cramer, Theorem 3.6](https://arxiv.org/pdf/1907.09635#page=12) and [Conjecture 5.1](https://arxiv.org/pdf/1907.09635#page=16)
- [Michiya Mori, Theorem 4](https://arxiv.org/pdf/2307.04463#page=3)
- [Masaki Izumi and Michiya Mori, Theorem 3](https://arxiv.org/pdf/2406.09234#page=2)

## Build

```sh
lake exe cache get
lake build
```
