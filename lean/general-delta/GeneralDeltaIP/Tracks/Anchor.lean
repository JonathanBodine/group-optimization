import GeneralDeltaIP.Tracks.Select

/-! # Robustness on smaller paths and sparse contacts inside a sheet -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

open Tracks

theorem Anchored.shrink (h : Anchored f R b c Q) (P : Linkage G m) (e : Fin m ↪ Fin r)
    (sub : ∀ i, (P.paths i).verts ⊆ (Q.paths (e i)).verts) : Anchored f R b c P := by
  intro X size T center
  refine le_trans ?_ (h X size T center)
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro i hi
  obtain ⟨x,mx,bad⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,x,sub i mx,bad⟩

theorem Anchored.pick (h : Anchored f R b c Q) (e : Fin m ↪ Fin r) :
    Anchored f R b c (Tracks.pick Q e) := h.shrink _ e (fun _ _ hx ↦ hx)

theorem Anchored.cut {A : Set (State V)} (h : Anchored f R b c Q)
    (cut : OnSide Q A P) : Anchored f R b c P := by
  obtain ⟨e,mem,_⟩ := cut
  exact h.shrink _ e fun i x hx ↦ ((mem i x).mp hx).1

theorem SparseSheet.inside_arms (h : SparseSheet f R b c z K) (region : D ≤ inside f R)
    {A : Set (State V)} (sheet : ∀ x ∈ A, mate x ∉ A) (hp : P.arcGraph ≤ spanIn D A)
    (hq : Q.arcGraph ≤ spanIn D A) (pos : 1 ≤ m) (anc : Anchored f R b c Q)
    (min : RelMinimal P Q.arcGraph) : ¬ CommonContacts P Q z (K*m) := by
  have sub : spanIn D A ≤ inside f R := fun _ _ h ↦ region h.1
  have one : OneSheet (spanIn D A) := ⟨A,sheet,fun _ _ e ↦ e.2⟩
  exact h _ sub one (regard P hp) (regard Q hq) pos anc min

end GroupOptimization.GeneralDeltaIP.Flow
