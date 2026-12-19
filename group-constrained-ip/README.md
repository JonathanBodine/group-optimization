# [Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity](group-constrained-ip.pdf)

**Authors:** Jonathan Bodine, Phillip Kerger

**Date:** 18 December 2026

## Abstract

Consider integer programs $\min\lbrace c^Tx: Ax\leq b,\,x\in\mathbb{Z}^n\rbrace$ with $A\in\mathbb{Z}^{m\times n}$, $b\in\mathbb{Z}^m$, and $c\in\mathbb{Q}^n$. For every fixed positive integer $\Delta$, it has long been conjectured that these problems can be solved in polynomial time when $A$ has full column rank and every $n\times n$ minor of $A$ has absolute value at most $\Delta$. Artmann, Weismantel, and Zenklusen resolved the bimodular case ($\Delta=2$) for arbitrary $m$ and $n$.

A matrix $A$ of full column rank is strictly $\Delta$-modular if every nonzero $n\times n$ minor has absolute value $\Delta$. Subsequent work gave randomized feasibility algorithms for this case when $\Delta=3$ or $4$. In this paper, we give a deterministic strongly polynomial optimization algorithm for the strictly $\Delta$-modular case for every fixed $\Delta$, resolving a conjecture of Nägele, Nöbel, Santiago, and Zenklusen. More generally, let $s$ be the rank of $A$ and suppose every $s\times s$ minor of $A$ has absolute value at most $\Delta$. We obtain a deterministic strongly polynomial algorithm when $A$ has a regular row matroid, even if regularity holds only after deleting a set of rows of bounded rank.

Our main algorithmic result is a deterministic strongly polynomial algorithm for integer programs with a totally unimodular constraint matrix and one additional constraint expressed in a fixed finite abelian group. Each variable is assigned a group element, and we prescribe the sum of these elements weighted by the corresponding variables. This captures any fixed number of simultaneous linear congruences modulo arbitrary fixed integers.

We also obtain a deterministic strongly polynomial algorithm when deleting a bounded number of rows and columns makes $A$ totally unimodular and every minor of $A$, of any order, has absolute value at most $\Delta$. This bound applies to the original matrix, including minors that involve the deleted rows or columns.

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
