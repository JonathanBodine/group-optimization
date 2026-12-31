import GeneralDeltaChallenges.CarveHide
import GeneralDeltaIP.FacesExtra.Results

/-! # Replacing physical labels by loops and parallel copies -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Relations WallGraph Faces Function
open scoped Classical

variable {E V I F : Type} [Fintype E] [Fintype I] {m : ℕ}

private theorem reindex (a b : I → V) (H : Set E) (p : Fin m → V)
    (i : E → I) (inj : Injective i) (c d : I → F) (q : Fin m → F) :
    Witness a b (i '' H) p c d q ↔
    Witness (a ∘ i) (b ∘ i) H p (c ∘ i) (d ∘ i) q := by
  have dot (x : Bits V) (z : Bits I) :
      Surface.word (a ∘ i) (b ∘ i) H x ⬝ᵥ (z ∘ i) =
        Surface.word a b (i '' H) x ⬝ᵥ z := by
    change H.indicator (Clique.cuts (a ∘ i) (b ∘ i) x) ⬝ᵥ (z ∘ i) =
      (i '' H).indicator (Clique.cuts a b x) ⬝ᵥ z
    refine Fintype.sum_of_injective i inj _ _ ?_ ?_
    · intro j out
      rw [Set.indicator_of_notMem (show j ∉ i '' H from fun h ↦ out (Set.image_subset_range _ _ h)),
        zero_mul]
    intro j
    by_cases h : j ∈ H
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (Set.mem_image_of_mem i h)]
      rfl
    have absent : i j ∉ i '' H := by
      rintro ⟨k,hk,eq⟩
      exact h (inj eq ▸ hk)
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem absent]
    rfl
  have law (z : Bits I) (s : Bits (Fin m)) :
      (Faces.cycle a b (i '' H) p z s ↔ sides c d (i '' H) q z s) ↔
      (Faces.cycle (a ∘ i) (b ∘ i) H p (z ∘ i) s ↔ sides (c ∘ i) (d ∘ i) H q (z ∘ i) s) := by
    simp only [Faces.cycle,dot,sides,Set.forall_mem_image,comp_apply]
  have around : adjacent a b (i '' H) p c d q ↔
      adjacent (a ∘ i) (b ∘ i) H p (c ∘ i) (d ∘ i) q := by
    simp only [adjacent,Set.forall_mem_image,Angular.incident,comp_apply]
  constructor
  · intro h
    refine ⟨fun z s ↦ ?_,around.mp h.around⟩
    have eq : extend i z 0 ∘ i = z := funext (inj.extend_apply z 0)
    simpa only [eq] using (law (extend i z 0) s).mp (h.law _ _)
  intro h
  exact ⟨fun z s ↦ (law z s).mpr (h.law _ _),around.mpr h.around⟩

private theorem disk_image (a b : I → V) (H : Set E) (p : Fin m → V)
    (i : E → I) (inj : Injective i) :
    Disk a b (i '' H) p ↔ Disk (a ∘ i) (b ∘ i) H p := by
  constructor
  · rintro ⟨F,fin,live,c,d,q,h⟩
    exact ⟨F,fin,live,_,_,q,(reindex a b H p i inj c d q).mp h⟩
  rintro ⟨F,fin,live,c,d,q,h⟩
  let k : I → F := fun _ ↦ Classical.choice live
  refine ⟨F,fin,live,extend i c k,extend i d k,q,(reindex a b H p i inj _ _ q).mpr ?_⟩
  rw [show extend i c k ∘ i = c from funext (inj.extend_apply c k),
    show extend i d k ∘ i = d from funext (inj.extend_apply d k)]
  exact h

theorem relabel_of_forget : Forget → Relabel := by
  intro forget E V I _ _ m a b H p l r L disk valid
  let x := Sum.elim a l
  let y := Sum.elim b r
  let K : Set (E ⊕ I) := Sum.inl '' H
  have old : Disk x y K p := (disk_image x y H p Sum.inl Sum.inl_injective).mpr disk
  have enlarged : Disk x y (K ∪ Sum.inr '' L) p := by
    induction L, L.toFinite using Set.Finite.induction_on with
    | empty => simpa using old
    | @insert j L fresh _ ih =>
      have prev := ih (fun i hi ↦ valid i (Set.mem_insert_of_mem j hi))
      rw [Set.image_insert_eq,Set.union_insert]
      refine extra x y p _ _ ?_ ?_ prev
      · simp [K,fresh]
      rcases valid j (Set.mem_insert _ _) with eq | ⟨e,he,edge⟩
      · exact Or.inl eq
      exact Or.inr ⟨Sum.inl e,Or.inl (Set.mem_image_of_mem Sum.inl he),edge⟩
  exact (disk_image x y L p Sum.inr Sum.inr_injective).mp (forget enlarged Set.subset_union_right)

end GroupOptimization.GeneralDeltaIP.Carve
