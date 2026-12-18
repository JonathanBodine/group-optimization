# [Submodular Minimization under Congruence Constraints for Every Fixed Modulus](congruency-submodular.pdf)

**Authors:** Jonathan Bodine, Phillip Kerger

**Date:** 18 December 2026

## Abstract

Submodular function minimization is solvable in strongly polynomial time, but imposing an additional cardinality constraint already makes the problem NP-hard. A natural question is whether the problem remains polynomial-time solvable when the cardinality of the minimizing set is prescribed modulo a fixed integer $m$. Nägele, Sudakov, and Zenklusen gave a strongly polynomial algorithm for this problem when $m$ is a prime power and left open the case of moduli with several distinct prime factors.

In this paper, we resolve this question by giving a deterministic strongly polynomial algorithm for submodular minimization under a cardinality congruence for every fixed modulus. More generally, our algorithm handles any fixed number of simultaneous linear congruences with arbitrary integer coefficients and arbitrary fixed moduli. The submodular function is given by a value oracle on an explicitly represented ring family, that is, a family of sets closed under union and intersection.

We establish a stronger result that allows the congruence constraints to be specified after the submodular minimization problems have been solved. Given a submodular function on a ground set of $n$ elements and a fixed finite abelian group $G$ of order $m$, we construct a list of $n^{O(m)}$ sets with the following property: For every assignment of group elements to the ground set and every attainable prescribed sum, the list contains a minimum-value set whose elements have that sum.

As applications, we obtain deterministic strongly polynomial algorithms for minimum cuts and maximum-weight closures in directed graphs subject to congruence constraints on the total weight of the vertices on the selected side of the cut or in the closure.

**Keywords:** submodular minimization, congruence constraints, finite abelian groups, strongly polynomial algorithms, transversals, ring families

**MSC 2020:** 90C27 (primary); 68Q25, 05D15, 11B75 (secondary)

## Contents

- `congruency-submodular.pdf`: the paper.
- `source/`: LaTeX sources. Run `latexmk -pdf main.tex` there with biblatex and Biber. For [Tectonic](https://tectonic-typesetting.github.io) with bundle v33, use `tectonic main.tex` with Biber 2.17 on your path as `tectonic-biber` or `biber`.
- `SCOPE.md`: what the Lean formalization proves and how each formal statement relates to the paper. The statement-only files are in `../lean/Challenges/CongruencySubmodular/`; to check the proofs, see the repository README.

## Use of AI

The results and proofs in this paper were derived with the help of AI agents, which also assisted in drafting the manuscript. The authors directed the work and take full responsibility for its content and all statements therein. All numbered results are formally verified in Lean 4; see https://github.com/JonathanBodine/group-optimization.

## License

© 2026 Jonathan Bodine and Phillip Kerger. The paper (PDF and LaTeX sources) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see [LICENSE](LICENSE).

## Citation

```bibtex
@misc{congruencysubmodular2026,
  author = {Jonathan Bodine and Phillip Kerger},
  title  = {{Submodular Minimization under Congruence Constraints for Every Fixed Modulus}},
  year   = {2026},
  note   = {Preprint}
}
```
