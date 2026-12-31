import GeneralDeltaChallenges.TrackContacts
import GeneralDeltaIP.ClipMinimal.Lists

/-! # Passing to a subfamily and an induced digraph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tracks

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall

variable {U : Type} {D H : Digraph U} {m n r : ℕ}

def pick (P : Linkage D m) (e : Fin n ↪ Fin m) : Linkage D n :=
  ⟨fun i ↦ P.paths (e i), fun _ _ ne ↦ P.disjoint (e.injective.ne ne)⟩

theorem pick_arcs (P : Linkage D m) (e : Fin n ↪ Fin m) :
    (pick P e).arcGraph ≤ P.arcGraph := by
  rintro _ _ ⟨i,a⟩
  exact ⟨e i,a⟩

theorem pick_ends [DecidableEq U] (P : Linkage D m) (e : Fin n ↪ Fin m) :
    (pick P e).starts ⊆ P.starts ∧ (pick P e).ends ⊆ P.ends := by
  constructor <;> intro x hx <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hx <;>
    exact mem_image.mpr ⟨e i,mem_univ _,rfl⟩

theorem pick_heavy (P : Linkage D m) (Q : Linkage D r) (z : ℕ) (e : Fin n ↪ Fin m) :
    heavy (pick P e) Q z ⊆ heavy P Q z := by
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans ?_⟩
  exact card_le_card_of_injOn e (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    e.injective.injOn

theorem underlying (P : Linkage D m) : P.arcGraph ≤ D := by
  rintro x y ⟨i,h⟩
  exact Clip.chain_iff.mp (P.paths i).chain x y h

def regard (P : Linkage D m) (h : P.arcGraph ≤ H) : Linkage H m :=
  ⟨fun i ↦ ⟨⟨_,(P.paths i).nonempty,(Clip.self_chain P i).imp fun _ _ a ↦ h a⟩,
    (P.paths i).nodup⟩, P.disjoint⟩

theorem supported {P : Linkage D m} {A : Set U}
    (h : ∀ i, ∀ x ∈ (P.paths i).verts, x ∈ A) : P.arcGraph ≤ spanIn D A := by
  rintro _ _ ⟨i,a⟩
  obtain ⟨l,r⟩ := List.of_mem_zip a
  exact ⟨underlying P ⟨i,a⟩,h i _ l,h i _ (List.mem_of_mem_tail r)⟩

theorem clipped {P : Linkage D m} {C : Linkage D r} {A : Set U} (h : OnSide P A C) :
    C.arcGraph ≤ spanIn D A := by
  obtain ⟨_,mem,_⟩ := h
  exact supported fun i x hx ↦ ((mem i x).mp hx).2

end GroupOptimization.GeneralDeltaIP.Flow.Tracks
