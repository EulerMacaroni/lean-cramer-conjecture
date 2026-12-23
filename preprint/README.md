# [From projections to nilpotents via determinants and frames](article.pdf)

December 23, 2026 · Review draft

## Citation

```bibtex
@misc{DeterminantsFrames2026,
  key          = {From projections to nilpotents},
  title        = {From projections to nilpotents via determinants and frames},
  howpublished = {Preprint},
  year         = {2026},
  month        = dec,
  url          = {https://github.com/EulerMacaroni/lean-cramer-conjecture/blob/main/preprint/article.pdf}
}
```

## Reproduce

Build the [LaTeX source](build/source/article.tex) with `make -C build/source` from this directory. This requires pdfLaTeX and latexmk.

The paper accompanies [Lean revision `c225b86`](https://github.com/EulerMacaroni/lean-cramer-conjecture/tree/c225b8616b5301885e490aa09bd35128ef817678). From the repository root, run

```sh
lake exe cache get
lake build --wfail
lake env leanchecker
```
