-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.HP25.Prop34Tools
import GraphMinor.HP25.Prop22
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Proposition 3.4: edge decompositions

Humeau and Pous, arXiv:2505.16431v2, Proposition 3.4 (page 10). "Let $G$ be a web with frame $C$.
The following holds:
1. $G$ is the edge composition of two webs if and only if there is a pair of vertices of $G$ which
are not $C$-connected.
2. for all vertices $x,y$, either $x$ is $C$-connected to $y$, or there exists a pair of vertices
$c,c'\in C-x-y$ separating $x$ from $y$ and such that $G$ is the edge composition of two webs along
$cc'$,
3. for every vertex $x$ and every subpath $P$ of $C$, either $x$ is $C$-connected to $P$, or there
are vertices $c,c'$ of $C-P-x$ separating $x$ from $P$ and such that $G$ is the edge composition of
two webs along $cc'$."

## The proof, and where it departs from the paper

The paper proves item 2 with Lemma 3.3 and crossings: it takes the frame vertices `c_x`, `c_x'` of
Lemma 3.3, shows that the frame vertices `C`-connected to `y` lie on one of the two arcs `P` of `C`
between them, takes `P` of minimum length, and then argues on a plane embedding ("Without being too
formal on the manipulation of such embeddings, the green area must correspond to an inner face of
the embedding, meaning a triangle"). The step "Since $x$ is not $C$-connected to $\mathring{P}$" is
not justified by the minimality of `P`: when `x` is `C`-connected to a vertex `v` inside `P`, and the
frame vertices `C`-connected to `y` are only the ends of `P` and `v`, no shorter arc and no crossing
is available. Excluding this case needs planarity beyond crossings.

We prove items 2 and 3 together, for a vertex `x` and a set `Z` of vertices that induces a connected
subgraph (`Z = {y}`, or the vertices of a subpath of `C`), by induction on the length of the frame:
* if `|C| = 3`, the web is a clique (Proposition 2.2), so `x` is adjacent to `Z`;
* if no two non-consecutive vertices of `C` are adjacent, all vertices are `C`-connected: the
  vertices off the frame are connected (`IsRibOn.no_chord`, from the fans of Proposition 2.3);
* otherwise a chord `cc'` splits the web into two webs (`WebData.split`, the plane argument of the
  paper). If `x` and `Z` lie on different sides, `{c, c'}` separates them. Otherwise we use the
  induction hypothesis on the side that holds `x` and meets `Z`; a walk that avoids the separating
  pair of that side can be folded back into the side (`reach_side`).
-/

public section

namespace GraphMinor.HP25

open SimpleGraph Set PlaneEmbedding

variable {V : Type*} {G : SimpleGraph V}

/-! ### Small facts -/

theorem restrict_le (G : SimpleGraph V) (X : Set V) : restrict G X ≤ G := fun _ _ h => h.1

/-! ### Webs without chords -/


/-! ### Facts about edge compositions -/

/-! ### Items 2 and 3, by induction on the length of the frame -/

/-! ### Proposition 3.4 and Corollary 3.5 -/


end GraphMinor.HP25
