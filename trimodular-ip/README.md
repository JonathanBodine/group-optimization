# [A Strongly Polynomial Algorithm for Trimodular Integer Programming](trimodular-ip.pdf)

Jonathan Bodine and Phillip Kerger · University of California, Berkeley

[PDF](trimodular-ip.pdf) · [LaTeX](source/main.tex) · [Statement index](SCOPE.md) · [Lean project](../lean/trimodular) · [Verification record](../lean/trimodular/verification)

## Abstract

It has long been conjectured that integer linear programs $\max\lbrace c^\top x : Ax \le b,\ x \in \mathbb Z^n\rbrace$ can be solved in polynomial time whenever $A$ and $b$ are integral, $c$ is rational, and all rank-order subdeterminants of $A$ are bounded in absolute value by a fixed integer $\Delta$. In the unimodular case ($\Delta = 1$), every vertex of the linear programming relaxation is integral. In 2017, Artmann, Weismantel, and Zenklusen gave a strongly polynomial algorithm for the bimodular case ($\Delta = 2$). In this paper, we give a deterministic strongly polynomial algorithm for the trimodular case ($\Delta = 3$).

**Keywords**  Integer programming, $\Delta$-modular matrices, bounded subdeterminants, total unimodularity, strongly polynomial algorithms

**MSC 2020**  90C10 (primary), 90C27 and 68Q25 (secondary)

## Reading and reproducing the results

Appendix D describes the computation model and lists the main Lean statements.
[The full index](SCOPE.md) links each result to the corresponding lines of the paper, the independent Lean proposition and the proof.
[Theorem 1.1](../lean/trimodular/challenge-trimodular.lean) gives a single deterministic program for all dimensions and all promised inputs.
See the [replay instructions](../lean/trimodular/README.md#checking) for checking the formalization.

Run `latexmk -pdf main.tex` in `source/` with a current TeX Live installation and Biber.
The source includes the generated `main.bbl` from Overleaf.

## Use of AI

AI agents helped derive the results and proofs and drafted the manuscript. The authors directed the work and take full responsibility for its content. See the disclosure and accompanying remark after Appendix D.

## Citation

```bibtex
@misc{bodinekerger2026trimodular,
  author = {Jonathan Bodine and Phillip Kerger},
  title  = {{A Strongly Polynomial Algorithm for Trimodular Integer Programming}},
  year   = {2026},
  note   = {Preprint},
  url    = {https://github.com/JonathanBodine/group-optimization/tree/main/trimodular-ip}
}
```

## License

© 2026 Jonathan Bodine and Phillip Kerger. The paper and its sources are licensed under [CC BY 4.0](LICENSE).
