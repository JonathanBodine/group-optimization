-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.HP25.Prop23
import GraphMinor.HP25.WebPath
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Lemma 3.3

Humeau and Pous, arXiv:2505.16431v2, Lemma 3.3 (page 9): "Let $x$ be a vertex in a web $G$ with
frame $C$ such that $|C|\ge 4$. There exists a $C$-path $P$ between non-consecutive vertices $c_x$
and $c_x'$ of $C$ such that $x$ is $C$-connected to all vertices of $P$."

"`x` is `C`-connected to `v`" is `IsConnectedAvoiding G {z | z ∈ C} x {v}`: a path from `x` to `v`
with no inner vertex on `C` (Section 2.1, page 5: "A third set of vertices $U$ is *$H$-connected
to $K$* when there is a $H$-path from $U$ to $K$").

We follow the paper's proof. It first treats a rib (`lemma_3_3_rib`), with all paths in the rib.
* `x ∈ C`: by Proposition 2.3 the neighbours of `x` form a path `F` from the predecessor to the
  successor of `x` on `C`. If `F` has no inner vertex on `C`, it is the path. Otherwise an inner
  vertex `y` of `F` on `C` is adjacent to `x` and not consecutive with it, and the path is `xy`.
* `x ∉ C`: ribs are connected (`IsRibEmbedding.reach_frame`). Take a path `P` from `x` to a vertex
  `c` of `C` with no inner vertex on `C`, and let `u` be its first vertex adjacent to `c`. The
  neighbours of `c` form a path from `d` to `d'` (Proposition 2.3) through `u`; it gives paths `Q`
  and `R` from `u` to `d` and to `d'`, disjoint except for `u`. Let `c_x` and `c_x'` be their first
  vertices on `C`. The paper shows that `c_x` and `c_x'` are not consecutive since otherwise the
  edge `c c_x` would bound three faces. We use the form of this fact given by Proposition 2.3: two
  neighbours of `c` are adjacent only when they are consecutive on the path of neighbours of `c`,
  and `u` lies between `c_x` and `c_x'` on it.

Then the web (`lemma_3_3`). The paper: "It is sufficient to prove the statement for ribs. ... two
clique vertices are $C$-connected in $G$ if and only if two of their rib neighbours are
$C$-connected in the rib of $G$." For a clique vertex `x` on the triangle `T`, we use a vertex of `T`
off `C` if there is one. If all of `T` is on `C`, two vertices of `T` are not consecutive on `C`
(since `|C| ≥ 4`), and the edge between them is the path.
-/

public section

namespace GraphMinor.HP25

open SimpleGraph Set PlaneEmbedding

variable {V : Type*} {G : SimpleGraph V}

/-! ### Walks -/

/-- The part of a walk up to its first vertex in `S`. -/
theorem exists_first_hit {W : Type*} {H : SimpleGraph W} (S : Set W) :
    ∀ {u v : W} (w : H.Walk u v), v ∈ S → ∃ s ∈ S, ∃ w' : H.Walk u s,
      (∀ y ∈ w'.support, y ∈ w.support) ∧ (∀ y ∈ w'.support, y ≠ s → y ∉ S) ∧
      (w.IsPath → w'.IsPath)
  | _, _, .nil, hv => ⟨_, hv, .nil, fun _ hy => hy,
      fun _ hy hne => by simp at hy; exact absurd hy hne, fun _ => Walk.IsPath.nil⟩
  | u, _, .cons h p, hv => by
    by_cases hu : u ∈ S
    · exact ⟨u, hu, .nil, fun y hy => by simp at hy; simp [hy],
        fun y hy hne => by simp at hy; exact absurd hy hne, fun _ => Walk.IsPath.nil⟩
    · obtain ⟨s, hs, w', h1, h2, h3⟩ := exists_first_hit S p hv
      refine ⟨s, hs, .cons h w', fun y hy => ?_, fun y hy hne => ?_, fun hp => ?_⟩
      · rw [Walk.support_cons, List.mem_cons] at hy ⊢
        rcases hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (h1 y hy)
      · rw [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hu
        · exact h2 y hy hne
      · rw [Walk.cons_isPath_iff] at hp ⊢
        exact ⟨h3 hp.1, fun hm => hp.2 (h1 u hm)⟩

/-! ### Lemma 3.3 for ribs -/

/-! ### Lemma 3.3 for webs -/

end GraphMinor.HP25
