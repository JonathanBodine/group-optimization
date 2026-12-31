import GeneralDeltaIP.SafeRequest.Exit

/-! # Bounding unsafe requests by physical sites

A path can fail at either endpoint, but a physical site can belong to
only one path. Counting the projections of all inaccessible states
at once gives the coefficient c + 1.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset DirectedPaths
open scoped Classical

variable {V I : Type} {D : Digraph (State V)} {n : ℕ}
    {L : Fin n → List (State V)}

private theorem count_hits (apart : Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j))))
    (Y : Finset V) (B : Finset (Fin n)) (hit : ∀ i ∈ B, ∃ x ∈ Y, x ∈ used (L i)) :
    B.card ≤ Y.card := by
  have pick (i : B) : ∃ x : Y, x.val ∈ used (L i.val) := by
    obtain ⟨x, hx, mem⟩ := hit _ i.property
    exact ⟨⟨x, hx⟩, mem⟩
  choose g hg using pick
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (apart (fun e ↦ ne (Subtype.ext e))) (hg i) (by rw [eq]; exact hg j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

theorem safe_entries {f : I → Dart V} {R : Finset V} {b c : ℕ} {S : Finset (State V)}
    (sub : D ≤ inside f R) (entry : Entry f R b c S) (path : ∀ i, RegularPath D S (L i))
    (apart : Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j)))) :
    SafePaths f R b (c+1) L := by
  intro X small T center
  let bad := S.filter (fun v ↦ ¬ ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X))
  have size : (sites bad ∪ X).card ≤ (c+1)*X.card := by
    rw [Nat.add_mul, one_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (entry X small T center)) _)
  refine (count_hits apart (sites bad ∪ X) _ ?_).trans size
  intro i hi
  obtain ⟨_, v, hv, out⟩ := mem_filter.mp hi
  obtain ⟨chain, nodup, ne, first, last⟩ := path i
  let p : DirPath (inside f R) :=
    ⟨⟨L i, ne, chain.imp fun _ _ h ↦ sub h⟩, nodup.of_map _⟩
  by_contra none
  have avoid (u : State V) (hu : u ∈ L i) : u.1 ∉ sites bad ∪ X :=
    fun h ↦ none ⟨_, h, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hu, rfl⟩)⟩
  have good (u : State V) (hu : u ∈ S) (free : u.1 ∉ sites bad ∪ X) :
      ∃ x ∈ T, WalkAvoiding (inside f R) x u (both X) := by
    by_contra miss
    exact free (mem_union_left _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hu, miss⟩)))
  have enter := good _ first (avoid _ (List.head_mem _))
  have leave := exit_of_entry center (good _ last (avoid ((L i).getLast ne) (List.getLast_mem _)))
  rw [mate_twice] at leave
  have safe : p.toDirWalk.Avoids (both X) :=
    fun u hu mem ↦ avoid u hu (mem_union_right _ (in_both.mp mem))
  exact out (Access.through le_rfl center p enter leave safe v hv)

theorem safeRequest : SafeRequest := by
  intro V I f R b c D sub S entry n L path apart X small T center
  exact (safe_entries sub entry path apart X small T center).trans
    (Nat.mul_le_mul_right _ (by omega))

end GroupOptimization.GeneralDeltaIP.Flow
