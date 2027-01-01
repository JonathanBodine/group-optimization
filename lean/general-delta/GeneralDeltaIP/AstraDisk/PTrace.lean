import GeneralDeltaIP.AstraDisk.Gap

/-! # Finite unions of straight segments in the sphere -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma PTrace.plane (h : PTrace C) (hx : x ∈ C) : ∃ z : Plane, (z : Sphere) = x := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨z,_,rfl⟩ := hx
  exact ⟨z,rfl⟩

lemma PTrace.omit (h : PTrace C) : ∃ p, p ∉ C := by
  refine ⟨∞,fun m ↦ ?_⟩
  obtain ⟨z,e⟩ := h.plane m
  exact OnePoint.coe_ne_infty z e

lemma PTrace.union (h : PTrace A) (k : PTrace B) : PTrace (A ∪ B) := by
  obtain ⟨S,hs,rfl⟩ := h
  obtain ⟨T,ht,rfl⟩ := k
  refine ⟨S ∪ T,hs.union ht,?_⟩
  rw [← image_union]
  simp only [carrier,biUnion_union]

lemma PTrace.empty : PTrace ∅ := ⟨∅,finite_empty,by simp [carrier]⟩

lemma PTrace.biUnion {ι : Type*} {s : Set ι} {f : ι → Set Sphere} (hs : s.Finite)
    (h : ∀ i ∈ s, PTrace (f i)) : PTrace (⋃ i ∈ s, f i) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa using PTrace.empty
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact (h _ (mem_insert _ _)).union (ih fun j hj ↦ h _ (mem_insert_of_mem _ hj))

lemma PTrace.segment (p q : Plane) : PTrace (OnePoint.some '' seg p q) :=
  ⟨{(p,q)},finite_singleton _,by simp [carrier]⟩

lemma PTrace.finite (h : A.Finite) (m : ∀ z ∈ A, ∃ p : Plane, (p : Sphere) = z) :
    PTrace A := by
  rw [← biUnion_of_singleton A]
  apply PTrace.biUnion h
  intro z hz
  obtain ⟨p,rfl⟩ := m z hz
  simpa [seg] using PTrace.segment p p

lemma PTrace.polygonal {P : Set Plane} (h : Polygonal P) : PTrace (OnePoint.some '' P) := by
  obtain ⟨L,rfl⟩ := h
  induction L with
  | nil => simpa [polyline] using PTrace.empty
  | cons p L ih =>
    cases L with
    | nil => simpa [polyline,seg] using PTrace.segment p p
    | cons q L =>
      rw [polyline,image_union]
      exact (PTrace.segment p q).union ih

lemma PTrace.of_pieces {S : Set (Plane × Plane)} (hf : S.Finite)
    (h : ∀ e ∈ S, PTrace ((OnePoint.some '' seg e.1 e.2) ∩ A)) :
    PTrace ((OnePoint.some '' carrier S) ∩ A) := by
  simp only [carrier,image_iUnion,iUnion_inter]
  exact PTrace.biUnion hf h

end GroupOptimization.GeneralDeltaIP.Astra.Disk
