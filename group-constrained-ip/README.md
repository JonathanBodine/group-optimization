# [Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity](group-constrained-ip.pdf)

**Authors:** Jonathan Bodine, Phillip Kerger

**Date:** 18 December 2026

## Abstract

Integer programs $\min \lbrace c^Tx: Ax\leq b, x \in \mathbb{Z}^n\rbrace$ whose constraint matrix $A$ has maximal subdeterminants bounded in absolute value by a fixed $\Delta$ have long been conjectured to be solvable in polynomial time. Artmann, Weismantel, and Zenklusen resolved the bimodular case ($\Delta = 2$), and subsequent work developed randomized algorithms for the feasibility problem of the strictly $\Delta$-modular case, where the maximal subdeterminants are required to be exactly in $\lbrace-\Delta, 0, \Delta\rbrace$, for $\Delta = 3$ and $4$. In this paper, we provide a deterministic strongly polynomial time algorithm for the strictly $\Delta$-modular case for every fixed $\Delta$, resolving a conjecture of Nägele, Nöbel, Santiago, and Zenklusen. More generally, we obtain a deterministic strongly polynomial algorithm for $\Delta$-modular integer programs whose constraint matrix has a regular row matroid, even if regularity holds only after deleting a set of rows of bounded rank.

Our main algorithmic result is a deterministic strongly polynomial algorithm for integer programs with a totally unimodular constraint matrix and one additional constraint expressed in a fixed finite abelian group. Each variable is assigned a group element, and we prescribe the sum of these elements weighted by the corresponding variables. This captures any fixed number of simultaneous linear congruences modulo arbitrary fixed integers.

We also obtain a deterministic strongly polynomial algorithm for integer programs whose constraint matrix has bounded subdeterminants of all orders and can be made totally unimodular by deleting a bounded number of rows and columns.

**Keywords:** integer programming, total unimodularity, group constraints, $\Delta$-modular matrices, strongly polynomial algorithms, matroid decomposition

**MSC 2020:** 90C10 (primary); 90C27, 05B35, 68Q25 (secondary)

## Contents

- `group-constrained-ip.pdf`: the paper.
- `source/`: LaTeX sources. Run `latexmk -pdf main.tex` there with biblatex and Biber. For [Tectonic](https://tectonic-typesetting.github.io) with bundle v33, use `tectonic main.tex` with Biber 2.17 on your path as `tectonic-biber` or `biber`.
- `SCOPE.md`: what the Lean formalization proves and how each formal statement relates to the paper. The statement-only files are in `../lean/Challenges/GroupConstrainedIP/`; to check the proofs, see the repository README.

## Use of AI

The results and proofs in this paper were derived with the help of AI agents, which also assisted in drafting the manuscript. The authors directed the work and take full responsibility for its content and all statements therein. All numbered results are formally verified in Lean 4; see https://github.com/JonathanBodine/group-optimization.

## License

© 2026 Jonathan Bodine and Phillip Kerger. The paper (PDF and LaTeX sources) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see [LICENSE](LICENSE).

## Citation

```bibtex
@misc{groupconstrainedip2026,
  author = {Jonathan Bodine and Phillip Kerger},
  title  = {{Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity}},
  year   = {2026},
  note   = {Preprint}
}
```
