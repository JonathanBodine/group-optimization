import GeneralDeltaIP.HeightScheme.Long

/-! # Short-cycle elimination with at most one anchor per step -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

open Gain Terrain Finset Matrix
open scoped Classical
open private walkSet emptyLive from GeneralDeltaIP.HeightAnchor.Results

private theorem orient {V : Type} {G : Mirror V} {F : Finset V} {K : ℕ}
    (short : G.Short F K) : ∃ A B : Finset V, A.card ≤ K ∧ G.Stable B ∧ G.Bad B ∧
      A ⊆ B ∧ ∀ v ∈ B, v ∈ A ∨ G.rev v ∈ A := by
  obtain ⟨v,ne,m,le,walk⟩ := short
  obtain ⟨S,size,path⟩ := walkSet walk
  let A := S.erase (G.rev v)
  let B := A ∪ A.image G.rev
  have sub : S ⊆ B := by
    intro w hw
    by_cases e : w = G.rev v
    · exact mem_union_right _ (mem_image.mpr ⟨v,mem_erase.mpr ⟨ne.symm,path.left⟩,e.symm⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨e,hw⟩)
  have either (w) (hw : w ∈ B) : w ∈ A ∨ G.rev w ∈ A := by
    rcases mem_union.mp hw with h | h
    · exact .inl h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact .inr (by simpa using hx)
  refine ⟨A,B,?_,?_,⟨m,v,ne,m,le_rfl,path.mono sub⟩,subset_union_left,either⟩
  · unfold A
    rw [card_erase_of_mem path.right]
    omega
  intro w hw
  rcases either w hw with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  exact mem_union_left _ h

theorem drop {n k q K H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
    (F : Finset (Fin n)) (ok : D.Valid) (clean : D.Clean F) (pres : D.Presents U F)
    (bound : D.Bounded F H) (pack : D.G.Pack univ (q+1)) (short : D.G.Short univ K) :
    ∃ (Z : Finset (Fin n)) (E : Atlas n), Z.card ≤ K*(2*H) ∧
      E.Valid ∧ E.Presents U (F \ Z) ∧ E.Bounded (F \ Z) H ∧ E.G.Pack univ q := by
  obtain ⟨A,B,size,stable,bad,incl,either⟩ := orient short
  choose Z _ cost cert using fun v : ↥A ↦ anchor D F ok clean bound B stable v (incl v.property)
  let S := univ.biUnion Z
  have main (v) (hv : v ∈ A) : D.Forced (F \ S) v := by
    have sub : Z ⟨v,hv⟩ ⊆ S := fun _ hi ↦ mem_biUnion.mpr ⟨⟨v,hv⟩,mem_univ _,hi⟩
    intro p odd tests
    exact cert ⟨v,hv⟩ p odd fun j h ↦ tests j (emptyLive (sdiff_subset_sdiff Subset.rfl sub) h)
  have forced (v) (hv : v ∈ B) : D.Forced (F \ S) v := by
    rcases either v hv with h | h
    · exact main v h
    intro p odd tests
    have eq := main _ h p odd tests
    rwa [odd,neg_eq_zero] at eq
  have supp (x : Fin n → ℝ) (h : On (F \ S) x) : On F x :=
    fun i hi ↦ h i fun mem ↦ hi (sdiff_subset mem)
  obtain ⟨E,π,valid,_,presents,bounded,contr,fixed⟩ := contract D U (F \ S) ok
    (fun x h ↦ pres x (supp x h)) (fun x p h ↦ bound x p (supp x h))
  refine ⟨S,E,?_,valid,presents,bounded,packingContraction D.G E.G π contr q ?_⟩
  · refine (card_biUnion_le_card_mul univ Z (2*H) (fun v _ ↦ cost v)).trans
      (Nat.mul_le_mul_right _ ?_)
    simpa using size
  apply (pack.sdiff (subset_univ B) stable bad).mono
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun mem ↦ (mem_filter.mp hv).2 (fixed v (forced v mem))⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet
