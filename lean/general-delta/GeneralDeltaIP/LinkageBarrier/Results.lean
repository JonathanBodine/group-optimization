import GeneralDeltaIP.LinkagePaths.Results
import GeneralDeltaIP.LinkageCapacity.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # A smallest barrier and a matching family of connected sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

theorem hit : Hit := by
  rintro E V a b A B D K cut S ⟨wholeS,⟨i,ai,si⟩,j,bj,sj⟩
  by_contra miss
  have safe (u) (hu : u ∈ S) (mem : u ∈ D ∪ K) : u ∈ D :=
    mem.resolve_right (fun hk ↦ miss ⟨u,hk,hu⟩)
  have all : S ⊆ D :=
    Tied.closed wholeS D si (safe _ si (cut.side ai))
      (fun u _ du v sv edge ↦ safe v sv (cut.stop u du v edge))
  exact Set.disjoint_left.mp cut.far (all sj) bj

theorem exactBarrier : Exact := by
  intro E V _ a b A B
  let F := {K | ∃ D, Barrier a b A B D K}
  have start : A ∈ F := ⟨∅,Set.subset_union_right,Set.empty_disjoint _,
    Set.empty_disjoint _,by simp⟩
  obtain ⟨K,⟨D,cut⟩,min⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨A,start⟩
  rcases alternatives a b A B K.ncard with ⟨P,routes,eq⟩|⟨D',K',cut',lt⟩
  · exact ⟨D,K,P,cut,routes,eq.symm⟩
  exact (lt.not_ge (min K' ⟨D',cut'⟩)).elim

end GroupOptimization.GeneralDeltaIP.Linkage
