import GeneralDeltaIP.ClipMinimal.Lists

/-! # Reversing linkages and their minimality certificates -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Clip

open DirectedPaths Finset

variable {U : Type} {D H G : Digraph U} {n : ℕ}

def opp (D : Digraph U) : Digraph U := ⟨fun x y ↦ D.Adj y x⟩

def rev (P : Linkage D n) : Linkage (opp D) n where
  paths i := {
    verts := (P.paths i).verts.reverse
    nonempty := by simp [(P.paths i).nonempty]
    chain := List.isChain_reverse.mpr (P.paths i).chain
    nodup := by simpa using (P.paths i).nodup }
  disjoint := fun i j h _ a b ↦ P.disjoint h (List.mem_reverse.mp a) (List.mem_reverse.mp b)

theorem rev_arcs (P : Linkage D n) {x y} : (rev P).arcGraph.Adj x y ↔ P.arcGraph.Adj y x := by
  constructor
  · rintro ⟨i, h⟩
    have c : (P.paths i).verts.reverse.IsChain (fun a b ↦ P.arcGraph.Adj b a) :=
      List.isChain_reverse.mpr (self_chain P i)
    exact chain_iff.mp c _ _ h
  rintro ⟨i, h⟩
  have c : (P.paths i).verts.reverse.IsChain (rev P).arcGraph.Adj := self_chain (rev P) i
  exact chain_iff.mp (List.isChain_reverse.mp c) _ _ h

variable [DecidableEq U]

theorem rev_starts (P : Linkage D n) : (rev P).starts = P.ends :=
  image_congr (fun _ _ ↦ List.head_reverse _)

theorem rev_ends (P : Linkage D n) : (rev P).ends = P.starts :=
  image_congr (fun _ _ ↦ List.getLast_reverse _)

theorem rev_minimal (P : Linkage D n) (minimal : RelMinimal P H) :
    RelMinimal (rev P) (opp H) := by
  rintro x y arc out ⟨L, start, finish⟩
  apply minimal y x ((rev_arcs P).mp arc) out
  have le : opp (deleteArc (opp H ⊔ (rev P).arcGraph) x y) ≤
      deleteArc (H ⊔ P.arcGraph) y x := by
    intro a b h
    refine ⟨h.1.imp id (rev_arcs P).mp, fun eq ↦ h.2 ?_⟩
    exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1
  let Q : Linkage (deleteArc (H ⊔ P.arcGraph) y x) n :=
    ⟨fun i ↦ ⟨⟨_, ((rev L).paths i).nonempty,
      ((rev L).paths i).chain.imp (fun _ _ h ↦ le h)⟩, ((rev L).paths i).nodup⟩,
      (rev L).disjoint⟩
  exact ⟨Q, (rev_starts L).trans (finish.trans (rev_ends P)),
    (rev_ends L).trans (start.trans (rev_starts P))⟩

end GroupOptimization.GeneralDeltaIP.Flow.Clip
