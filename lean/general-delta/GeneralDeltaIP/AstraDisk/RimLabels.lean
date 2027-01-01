import GeneralDeltaIP.AstraDisk.RestrictDisk

/-! # The augmented graph has exactly the edges of the scene, up to orientation -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph
open scoped Classical

namespace Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

variable {E V F : Type} {m n : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {c d : E → F} {q : Fin (m+1) → F}
    {L : List (Record (E ⊕ Fin (m+1)) (F ⊕ Unit))} {x : F ⊕ Unit}
    {U W D : Set Sphere}
    {H : Set E} {v : Fin (n+1) → V} {r : Fin (n+1) → E} {A : Set V} {t : Bits F}

variable {G : Set E} {e : Fin (m+1) → E} {I : Type}

def labels (H : Set E) (e : Fin (m+1) → E) : H ⊕ Fin (m+1) → E := Sum.elim Subtype.val e

lemma label_inj (g : Carve.Loop a b G p e) (sep : Disjoint H (range e)) :
    Injective (labels H e) := by
  rintro (i|i) (j|j) eq
  · exact congrArg _ (Subtype.ext eq)
  · exact (disjoint_left.mp sep i.property ⟨j,eq.symm⟩).elim
  · exact (disjoint_left.mp sep j.property ⟨i,eq⟩).elim
  exact congrArg _ (g.labels eq)

lemma label_range (H : Set E) (e : Fin (m+1) → E) : range (labels H e) = H ∪ range e := by
  apply Subset.antisymm
  · rintro _ ⟨i|i,rfl⟩
    · exact .inl i.property
    exact .inr (mem_range_self i)
  rintro y (m|⟨i,rfl⟩)
  · exact ⟨.inl ⟨y,m⟩,rfl⟩
  exact ⟨.inr i,rfl⟩

lemma label_join (H : Set E) (g : Carve.Loop a b G p e) (i) :
    Interior.join a b (labels H e i) (first (a ∘ Subtype.val) p i)
      (last (b ∘ Subtype.val) p i) := by
  cases i with
  | inl i => exact .inl ⟨rfl,rfl⟩
  | inr i => exact g.join i

lemma label_tied {j : I → E} {l r : I → V}
    (t : Tied a b G (vertices a b G)) (sur : range j = G)
    (inc : ∀ i, Interior.join a b (j i) (l i) (r i)) :
    Tied l r univ (active l r) := by
  have sub : active l r ⊆ vertices a b G := by
    have m (i) : j i ∈ G := sur.le (mem_range_self _)
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) <;> rcases inc i with ⟨p,s⟩|⟨p,s⟩
    · exact .inl ⟨_,m i,p⟩
    · exact .inr ⟨_,m i,s⟩
    · exact .inr ⟨_,m i,s⟩
    exact .inl ⟨_,m i,p⟩
  intro w flat u k v g
  have step (i) : w (l i) = w (r i) :=
    flat _ (.inl (mem_range_self i)) _ (.inr (mem_range_self i)) ⟨i,trivial,.inl ⟨rfl,rfl⟩⟩
  have same (e) (m : e ∈ G) : w (a e) = w (b e) := by
    obtain ⟨i,rfl⟩ := sur.ge m
    rcases inc i with ⟨p,s⟩|⟨p,s⟩ <;> rw [p,s]
    · exact step i
    exact (step i).symm
  refine t w ?_ _ (sub k) _ (sub g)
  rintro _ _ _ _ ⟨e,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact same _ h
  exact (same _ h).symm

lemma label_inside (e : Fin (m+1) → E) (g : Carve.Page a b H p c d q v r t A) :
    labels H e '' (Sum.inl '' Tiers.inside (c ∘ Subtype.val : H → F) (d ∘ Subtype.val) univ t
      (retained r g.row.sub)) = Tiers.inside c d H t r := by
  rw [image_image]
  change Subtype.val '' _ = _
  rw [Tiers.inside,image_union,←range_comp,show Subtype.val ∘ retained r g.row.sub = r from rfl]
  apply congrArg (fun B ↦ B ∪ range r)
  apply Subset.antisymm
  · rintro _ ⟨i,l,rfl⟩
    exact ⟨i.property,l.2⟩
  rintro i ⟨m,l⟩
  exact ⟨⟨i,m⟩,⟨trivial,l⟩,rfl⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
