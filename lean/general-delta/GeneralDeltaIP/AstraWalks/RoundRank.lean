import GeneralDeltaIP.FlowEquality.Link

/-! # Rectangular rank from a matching deficiency bound

This is the triangular elimination argument of Flow.Equality.skewMinor
and linkRank with the matching lemma abstracted out. We need to pay for
odd remnants by physical vertices instead of objects.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Flow.Equality
open Matrix Finset DirectedPaths
open scoped Classical
open private clean_insert extend from GeneralDeltaIP.FlowEquality.Minor
open private restrict_le from GeneralDeltaIP.FlowEquality.Link

private theorem minor_of_round :
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (p : ℕ),
    (∀ A, Covers (Edge (directed f)) A → ∃ X ⊆ A, X.card ≤ p ∧ Pairs (Edge (directed f)) (A \ X)) →
    ∀ A X Y, X ⊆ A → Y ⊆ A → PartialCover (Edge (directed f)) A X Y →
    ∃ (D : Finset (State V)) (B : Matrix (State V) (State V) ℂ),
      D.card ≤ p ∧ D ⊆ (A \ X) ∩ (A \ Y) ∧ Bᵀ = -B ∧
      (∀ i j, B i j ≠ 0 → i ∈ A ∧ j ∈ A ∧ Edge (directed f) i j) ∧
      CleanMinor B ((A \ X) \ D) ((A \ Y) \ D)
 := by
  intro V I _ f p pack A X Y sx sy cov
  induction A using Finset.strongInductionOn generalizing Y with
  | _ A ih =>
    have dec : (fun a b : State V ↦ Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (State V)) := Subsingleton.elim _ _
    obtain ⟨σ,bij,edge⟩ := cov
    rw [dec] at edge
    rw [← coe_sdiff,← coe_sdiff] at bij
    by_cases sub : Y ⊆ X
    · have eq : A \ X = A \ Y := eq_of_subset_of_card_le (fun z hz ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun a ↦ (mem_sdiff.mp hz).2 (sub a)⟩)
        (card_bij (fun x _ ↦ σ x) (fun _ m ↦ bij.mapsTo m)
          (fun _ h _ k ↦ bij.injOn h k) (fun _ m ↦ by
            obtain ⟨x,hx,e⟩ := bij.surjOn m
            exact ⟨x,hx,e⟩)).ge
      rw [← eq] at bij ⊢
      obtain ⟨D,incl,size,pairs⟩ := pack _ ⟨σ,bij,edge⟩
      obtain ⟨B,hB,clean⟩ := clean_pairs f _ pairs
      refine ⟨D,B,size,by simpa using incl,hB.1,?_,clean⟩
      intro i j nz
      obtain ⟨a,b,c⟩ := hB.2 i j nz
      exact ⟨sdiff_subset (sdiff_subset a),sdiff_subset (sdiff_subset b),c⟩
    obtain ⟨y,hy,out⟩ := not_subset.mp sub
    have m := sy hy
    have dom : y ∈ A \ X := mem_sdiff.mpr ⟨m,out⟩
    obtain ⟨hv,miss⟩ := mem_sdiff.mp (show σ y ∈ A \ Y from bij.mapsTo dom)
    have ne : σ y ≠ y := fun h ↦ miss (h.symm ▸ hy)
    have small := @PartialCover.remove (State V) (Edge (directed f)) A X Y y σ
    rw [dec] at small
    have smaller := small bij edge dom hy
    have sx' : X ⊆ A.erase y := fun z hz ↦
      mem_erase.mpr ⟨fun h ↦ out (h ▸ hz),sx hz⟩
    have sy' : insert (σ y) (Y.erase y) ⊆ A.erase y :=
      insert_subset (mem_erase.mpr ⟨ne,hv⟩) (erase_subset_erase _ sy)
    obtain ⟨D,B,size,incl,sk,allowed,clean⟩ := ih _ (erase_ssubset m) _ sx' sy' smaller
    have hB : Based f (A.erase y) B := ⟨sk,allowed⟩
    have more := extend hB m hv (edge _ dom)
    have yn : y ∉ D := fun e ↦ notMem_erase _ _ (sdiff_subset (mem_inter.mp (incl e)).1)
    have zn : σ y ∉ D := fun e ↦ (mem_sdiff.mp (mem_inter.mp (incl e)).2).2 (mem_insert_self ..)
    refine ⟨D,_,size,?_,more.1,more.2,clean_insert hB ?_ (mem_sdiff.mpr ⟨dom,yn⟩)
      (fun a ↦ (mem_sdiff.mp (sdiff_subset a)).2 hy)
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,miss⟩,zn⟩)⟩
    · intro i hi
      specialize incl hi
      simp only [mem_inter,mem_sdiff,mem_erase,mem_insert] at incl ⊢
      tauto
    have r : ((A \ X) \ D).erase y = (A.erase y \ X) \ D := by
      ext; simp [and_assoc]
    have c : ((A \ Y) \ D).erase (σ y) = (A.erase y \ insert (σ y) (Y.erase y)) \ D := by
      ext i
      by_cases h : i = y
      · simp [h,hy]
      simp [h,and_assoc,and_left_comm]
    rwa [r,c]

theorem rank_of_round :
  ∀ {V I U W : Type} [Fintype V] [Fintype I] [Fintype U] [Fintype W]
    (f : I → Dart V) (p n : ℕ) (c : I ⊕ V → ℂ) (s : U → State V) (t : W → State V),
    (∀ A, Covers (Edge (directed f)) A → ∃ X ⊆ A, X.card ≤ p ∧ Pairs (Edge (directed f)) (A \ X)) → (∀ e, c e ≠ 0) → (∀ v, c (.inr v) = 1) →
    Joins (directed f) (univ.image s) (univ.image t) n →
    n ≤ ((generic f c)⁻¹.submatrix (mate ∘ s) t).rank + p := by
  intro V I U W _ _ _ _ f p n c s t pack nz base joins
  obtain ⟨X,Y,right,left,sx,sy,cov⟩ := LooseCover.rectangular joins
  obtain ⟨D,B,size,sub,sk,allowed,clean⟩ := minor_of_round f p pack _ X Y
    (subset_univ _) (subset_univ _) cov
  obtain ⟨a,e⟩ := realize f (A := univ) (B := B) ⟨sk,allowed⟩ c nz
  rw [← e] at clean
  have lifted := clean_generic (poly f c) a (by
    rw [card_sdiff_of_subset (sub.trans inter_subset_left),
        card_sdiff_of_subset (sub.trans inter_subset_right),
        card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),sx,sy]) clean
  rw [image_image] at left
  rw [← sx]
  exact (nullity _ (generic_unit f c base) X Y D lifted).trans
    (Nat.add_le_add (restrict_le _ _ _ X Y right left) size)

end GroupOptimization.GeneralDeltaIP.Flow.Equality
