import GeneralDeltaIP.Mirror.Basic

/-! # Removing a set containing both lifts of a negative walk -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Mirror

open Finset Matrix Module Cap
open scoped Classical

variable {V : Type} {G : Mirror V} {S T D : Finset V} {r s n q : ℕ} {u v w : V}

theorem Stable.sdiff (hs : G.Stable S) (ht : G.Stable T) : G.Stable (S \ T) := by
  intro x hx
  obtain ⟨xs,xt⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hs x xs,fun e ↦ xt (by simpa using ht _ e)⟩

theorem Bad.nonempty (bad : G.Bad S) : S.Nonempty := by
  obtain ⟨_,v,_,near⟩ := bad
  exact ⟨v,near.left⟩

theorem Pack.zero (hp : G.Pack S 0) (hs : G.Stable S) : ¬ G.Bad S := by
  intro bad
  have h := hp {S} (fun X hx ↦ by
    rw [mem_singleton] at hx
    subst X
    exact ⟨Subset.rfl,hs,bad⟩) (by simp)
  simp at h

theorem Pack.sdiff (hp : G.Pack S (q+1)) (sub : D ⊆ S) (stable : G.Stable D)
    (bad : G.Bad D) : G.Pack (S \ D) q := by
  intro A ha hd
  have dis (X) (hx : X ∈ A) : Disjoint X D := by
    exact disjoint_left.mpr fun x mem ↦ (mem_sdiff.mp ((ha X hx).1 mem)).2
  have fresh : D ∉ A := by
    intro hd
    obtain ⟨x,hx⟩ := bad.nonempty
    exact disjoint_left.mp (dis D hd) hx hx
  have size : (insert D A).card ≤ q+1 := by
    apply hp
    · intro X hx
      rcases mem_insert.mp hx with rfl|mem
      · exact ⟨sub,stable,bad⟩
      exact ⟨(ha X mem).1.trans sdiff_subset,(ha X mem).2⟩
    intro X hx Y hy ne
    rcases mem_insert.mp hx with rfl|mem <;> rcases mem_insert.mp hy with rfl|mem'
    · exact (ne rfl).elim
    · exact (dis _ mem').symm
    · exact dis _ mem
    exact hd X mem Y mem' ne
  simpa [fresh] using size

theorem Pack.mono (hp : G.Pack S q) (sub : T ⊆ S) : G.Pack T q := by
  intro A ha
  exact hp A fun X hx ↦ ⟨(ha X hx).1.trans sub,(ha X hx).2⟩

end GroupOptimization.GeneralDeltaIP.Gain.Mirror
