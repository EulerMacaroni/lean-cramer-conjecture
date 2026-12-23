# Cramer's conjecture in Lean

For every rank-$r$ orthogonal projection $P\in M_n(\mathbb C)$ with $1\le r\le n$, Lean proves

$$
\min_{N^n=0}\|P-N\|_{\mathrm{op}}
=\frac{1}{2\cos\!\left(\frac{r\pi}{n+2r}\right)}.
$$

[The main theorems](CramerConjecture/GeneralUpper.lean) cover both a fixed projection and the minimum over all projections of rank $r$. The proof combines a [determinant lower bound](CramerConjecture/GeneralLower.lean) with a [frame construction](CramerConjecture/FrameSteps.lean) that attains it.

[Read the preprint (PDF)](preprint/article.pdf) · [Citation and LaTeX source](preprint/README.md)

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
