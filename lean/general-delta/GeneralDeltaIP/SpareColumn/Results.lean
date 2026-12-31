import GeneralDeltaChallenges.Buffers
import GeneralDeltaIP.CleanLines.Results

/-! # A clean exterior column with walks through the center

Each deleted site can meet one column and cause at most 78 further
columns to lose a root from the center. A remaining column beyond
the reserved part has both ends in the center in either reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset DirectedPaths
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w : ℕ}

theorem Mesh.spare (M : Mesh f h w) (pos : 2 ≤ h) {R : Finset V} {b o : ℕ}
    (wide : o + 79*b < w) (persist : Persistent f R b) (fixed : FixedMesh M R b 78)
    {X : Finset V} (cost : X.card ≤ b) :
    ∃ v : Fin w, o ≤ v.val ∧ Disjoint (M.line v) (X : Set V) ∧
      ∃ P : Bool → DirWalk (directed f),
        (∀ d, (P d).start = M.foot pos v d) ∧
        (∀ d, (P d).finish = mate (M.foot pos v (!d))) ∧
        ∀ d, ∀ x ∈ (P d).verts, x.1 ∉ X := by
  obtain ⟨T, center⟩ := persist X cost
  let A := univ.filter fun v : Fin w ↦ v.val < o
  let B := univ.filter fun v ↦ ¬ Disjoint (M.line v) (X : Set V)
  let C := univ.filter fun v ↦ ∃ i, M.root (i,v) ∉ T
  have reserved : A.card ≤ o := by
    rw [← card_range o]
    exact card_le_card_of_injOn Fin.val (fun _ hv ↦ mem_range.mpr (mem_filter.mp hv).2)
      Fin.val_injective.injOn
  have dirty : B.card ≤ X.card := dirty_bound M.line M.column_disjoint X
  have missing : C.card ≤ 78 * X.card := fixed X cost T center
  have room : (A ∪ B ∪ C).card < (univ : Finset (Fin w)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    omega
  obtain ⟨v, _, free⟩ := exists_mem_notMem_of_card_lt_card room
  simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt,
    not_not, not_exists] at free
  have foot (d) : M.foot pos v d ∈ T := by
    cases d
    · exact center.stable _ (free.2 _)
    exact free.2 _
  choose p start finish inside using fun d ↦ center.strong.2 _ (foot d) _
    (center.stable _ (foot (!d)))
  refine ⟨v, free.1.1, free.1.2, fun d ↦ (p d).toDirWalk, start, finish, ?_⟩
  intro d x hx
  exact (mem_sdiff.mp (center.sub (mem_image_of_mem Prod.fst (inside d x hx)))).2

end GroupOptimization.GeneralDeltaIP.Flow
