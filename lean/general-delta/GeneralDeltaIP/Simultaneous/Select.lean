import GeneralDeltaChallenges.Simultaneous
import GeneralDeltaIP.Tracks.Select

/-! # Selecting one reference that is light for all remaining requests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}

theorem Joins.thin {U : Type} {D : Digraph U} {S T : Finset U}
    (h : Joins D S T n) (le : k ≤ n) : Joins D S T k := by
  obtain ⟨P,hs,ht⟩ := h
  obtain ⟨l,r⟩ := Tracks.pick_ends P (Fin.castLEEmb le)
  exact ⟨_,l.trans hs,r.trans ht⟩

theorem select_light (light : PhysicalLight f R b c z B) (region : D ≤ inside f R)
    (disp : Displays f D) (paths : PhysicalPaths D L) (safe : SafePaths f R b c L)
    {A : Fin m → Finset (State V)}
    (req : ∀ i, Sheet (A i) ∧ Joins D (A i) ((A i).image mate) k)
    (size : m * B k < r) :
    ∃ j, ∀ i, ∃ P : Linkage D k, P.starts ⊆ A i ∧ P.ends ⊆ (A i).image mate ∧
      (univ.filter (fun a ↦ ¬ Disjoint (used (P.paths a).verts) (used (L j)))).card < z := by
  choose P hs ht cost using fun i ↦
    light D region disp L paths safe (A i) k (req i).1 (req i).2
  let bad i := crowded (P i) L z
  have count : (univ.biUnion bad).card < (univ : Finset (Fin r)).card := calc
    _ ≤ ∑ i, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, B k := sum_le_sum fun i _ ↦ cost i
    _ < _ := by simpa using size
  obtain ⟨j,_,good⟩ := exists_mem_notMem_of_card_lt_card count
  refine ⟨j,fun i ↦ ⟨P i,hs i,ht i,?_⟩⟩
  exact lt_of_not_ge fun h ↦ good (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,h⟩⟩)

theorem Entry.mono {T : Finset (State V)} (h : Entry f R b c S) (sub : T ⊆ S) :
    Entry f R b c T := by
  intro X size A center
  exact le_trans (card_le_card (filter_subset_filter _ sub)) (h X size A center)

theorem RegularPath.mono {T : Finset (State V)} {l : List (State V)}
    (h : RegularPath D T l) (sub : T ⊆ S) : RegularPath D S l := by
  obtain ⟨chain,nodup,ne,left,right⟩ := h
  exact ⟨chain,nodup,ne,sub left,sub right⟩

end GroupOptimization.GeneralDeltaIP.Flow
