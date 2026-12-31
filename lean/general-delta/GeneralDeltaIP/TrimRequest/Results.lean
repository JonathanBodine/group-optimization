import GeneralDeltaIP.TrimRequest.Path

/-! # Exterior requests with inherited access to a center

Every path of the original linkage retained inside the center supplies
two accessible terminals, using the center's closure under taking mates.
Only the two terminals of each exceptional path can fail.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

namespace Trim

variable {I V : Type} {f : I → Dart V} {R X : Finset V} {T : Finset (State V)}
  {n b : ℕ} {D : Digraph (State V)}

private theorem trivial_entry (cen : Center f (R \ X) T) {v : State V} (mem : v ∈ T) :
    ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X) := by
  have free : v ∉ both X := fun h ↦
    (mem_sdiff.mp (in_both.mp (sites_sub.mp cen.sub mem))).2 (in_both.mp h)
  exact ⟨v, mem, ⟨[v], by simp, by simp⟩, rfl, rfl, by simpa [DirWalk.Avoids] using free⟩

theorem entry (P : Linkage (inside f R) n) (Q : Linkage D n)
    (anchor : Anchored f R b 4 P) (sub : ∀ i, (Q.paths i).verts ⊆ (P.paths i).verts) :
    Entry f R b 8 (Q.starts ∪ Q.ends.image mate) := by
  intro X small T cen
  let bad := univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x ∉ T
  have count : bad.card ≤ 4 * X.card := anchor X small T cen
  let A := bad.image fun i ↦ (Q.paths i).start
  let B := bad.image fun i ↦ mate (Q.paths i).finish
  have size : (A ∪ B).card ≤ 8 * X.card := by
    have left : A.card ≤ bad.card := card_image_le
    have right : B.card ≤ bad.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  refine (card_le_card ?_).trans size
  intro v hv
  obtain ⟨port, fail⟩ := mem_filter.mp hv
  have missing : v ∉ T := fun h ↦ fail (trivial_entry cen h)
  rcases mem_union.mp port with left | right
  · obtain ⟨i, _, rfl⟩ := mem_image.mp left
    have hit : i ∈ bad := mem_filter.mpr ⟨mem_univ _, _, sub i (List.head_mem _), missing⟩
    exact mem_union_left _ (mem_image_of_mem _ hit)
  obtain ⟨w, hw, rfl⟩ := mem_image.mp right
  obtain ⟨i, _, rfl⟩ := mem_image.mp hw
  have hit : i ∈ bad := mem_filter.mpr ⟨mem_univ _, _, sub i (List.getLast_mem _),
    fun h ↦ missing (cen.stable _ h)⟩
  exact mem_union_right _ (mem_image_of_mem _ hit)

private theorem joins {U : Type} [DecidableEq U] {G : Digraph U}
    (P : Linkage G n) (g : U → U) (inv : Function.Involutive g) :
    Joins G (P.starts ∪ P.ends.image g) ((P.starts ∪ P.ends.image g).image g) n := by
  unfold Joins
  have eq : (fun a b : U ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq U) := Subsingleton.elim _ _
  rw [eq]
  refine ⟨P, subset_union_left, fun y hy ↦ ?_⟩
  exact mem_image.mpr ⟨g y, mem_union_right _ (mem_image_of_mem _ hy), inv y⟩

end Trim

theorem trimRequest : TrimRequest := by
  intro I V f R b n W H sheet incl P starts ends anchor contact reverse
  have paths (i : Fin n) : ∃ q : DirPath (exterior (inside f R) W),
      q.verts ⊆ (P.paths i).verts ∧ q.start ∈ W ∧ mate q.finish ∈ W := by
    refine Trim.clip sheet _ (incl (starts (mem_image_of_mem _ (mem_univ i)))) ?_
    obtain ⟨x, hx, eq⟩ := mem_image.mp (ends (mem_image_of_mem _ (mem_univ i)))
    rw [← eq, mate_twice]
    exact incl hx
  choose q sub first last using paths
  let Q : Linkage (exterior (inside f R) W) n :=
    ⟨q, fun i j ne _ hi hj ↦ P.disjoint ne (sub i hi) (sub j hj)⟩
  refine ⟨Q.starts ∪ Q.ends.image mate, ?_, Trim.entry P Q anchor sub,
    Trim.joins Q mate mate_twice⟩
  · intro x hx
    rcases mem_union.mp hx with left | right
    · obtain ⟨i, _, rfl⟩ := mem_image.mp left
      exact contact i _ (sub i (List.head_mem _)) (first i)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp right
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact reverse i _ (sub i (List.getLast_mem _)) (last i)

end GroupOptimization.GeneralDeltaIP.Flow
