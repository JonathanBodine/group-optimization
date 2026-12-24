import TrimodularIP.Caps.Translated

/-! # A pair witness in the new chart which misses a member of the triple -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {q : Fin n → ℤ} {i j k : ι}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' T' S' : Finset ι'} {μ : Fin n → ℝ}
  {m : SitesMap D F D' F' (thirdStep q) I I'}


omit [Fintype κ] in
theorem markedThrough (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hm : Marked D I T) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j)
    (hr : PairRow D F I i j r) : ∀ k ∈ T, Through D F I r k := by
  intro k hk
  by_cases hki : k = i
  · exact hki.symm ▸ hr.left
  by_cases hkj : k = j
  · exact hkj.symm ▸ hr.right
  have he : ({i,j,k} : Finset ι) = T :=
    eq_of_subset_of_card_le (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
      (by simp [hm.1,hne,Ne.symm hki,Ne.symm hkj])
  exact (spans_single h (no_two h hx) hr.free hr.left hr.right).2.2 _ (he.symm ▸ hm)

omit [Fintype κ] in
theorem dominantPair (h : LocalData D F γ I) (hi : i ∈ I) (hj : j ∈ I)
    (hd : Dominant D I (centered F r) {i,j}) : PairRow D F I i j r := by
  have ht := (hd.admissible h (insert_subset hi (singleton_subset_iff.mpr hj))).2.1
  refine ⟨fun z hz ↦ ?_,ht _ (by simp),ht _ (by simp)⟩
  have hl := hd z hz.1
  rw [score_over hz.2 (insert_subset hi (singleton_subset_iff.mpr hj)),score_bit (empty_subset _)]
    at hl
  simpa using hl

namespace RemovalRay

theorem newPair (A : RemovalRay D F I T r q) (h : LocalData D F γ I)
    (h' : LocalData D' F' γ' I') (m : SitesMap D F D' F' (thirdStep q) I I')
    (i j : I) (hne : i.val ≠ j.val) (hp : Dominant D I (centered F r) {i.val,j.val}) :
    ∃ s', PairRow D' F' I' (m.e i).val (m.e j).val s' ∧
      ∃ t : I, t.val ∈ T ∧ ¬ Through D' F' I' s' (m.e t).val := by
  obtain ⟨k,hk,hs⟩ := A.summand h i.property j.property hne hp
  obtain ⟨s',hs'⟩ := (m.shift_position k).2 hk
  have hn' : (m.e i).val ≠ (m.e j).val :=
    fun e ↦ hne (congrArg Subtype.val (m.e.injective (Subtype.ext e)))
  have hp' : Dominant D' I' (centered F' s') {(m.e i).val,(m.e j).val} := by
    intro y hy
    obtain ⟨k',hk'⟩ := (m.shift_centered r).1 A.one
    have hle : 0 ≤ position D' k' y := hy k'
    rw [hk'] at hle
    have hn := hs (m.L y) (by
      intro b hb
      obtain ⟨b',hb'⟩ := (m.shift_position b).1 hb
      rw [← hb'];exact hy b')
    have hw := m.weight y
    have hz : wt D I (thirdStep q) = 0 := by
      rw [thirdStep,map_smul,wt_eval,sum_eq_zero (mem_kernel.mp A.kernel),smul_zero]
    rw [Change.point,map_add,hz,zero_add] at hw
    rw [score,sum_pair hn',← wt_eval,hw,m.coordinate,m.coordinate,hs']
    rw [position_apply,position_apply,position_apply] at hn
    rw [position_apply]
    linarith only [hn,hle]
  have pr := dominantPair h' (m.e i).property (m.e j).property hp'
  obtain ⟨a,ha,x,hx,he⟩ := A.support k hk
  have hi : a ∈ I := by
    obtain ⟨_,⟨_,he⟩,_⟩ := hx
    exact (mem_footprint.mp (show a ∈ footprint D I _ by rw [he];simp)).1
  let t : I := ⟨a,hi⟩
  obtain ⟨y,hy⟩ := m.L.surjective (x - (2/3:ℝ) • realVec q)
  refine ⟨s',pr,t,ha,fun hu ↦ ?_⟩
  have hh := (throughLower h' (m.e t).property pr.free).mp hu _ (A.translatedFiber h t hx hy)
  rw [hs',hy,map_sub,map_smul,he,hk] at hh
  norm_num at hh

theorem unmark (A : RemovalRay D F I T r q) (h : LocalData D F γ I) (hx : Excludes D F γ)
    (h' : LocalData D' F' γ' I') (hx' : Excludes D' F' γ')
    (ht : m.Correspond T T') (hm : Marked D I T)
    (hf : Free D I (centered F r)) (hr : ∀ i ∈ T, Through D F I r i) :
    ¬ Marked D' I' T' := by
  intro hm'
  obtain ⟨a,b,_,hab,_,_⟩ := tripleIndices hm.1
  let i : I := ⟨a.val,ht.1 a.property⟩
  let j : I := ⟨b.val,ht.1 b.property⟩
  have hne : i.val ≠ j.val := fun e ↦ hab (Subtype.ext e)
  obtain ⟨s',pr,t,ht',hn⟩ := A.newPair h h' m i j hne
    (pairDominant h (no_two h hx) i.property j.property hne hf (hr _ a.property) (hr _ b.property))
  exact hn (markedThrough h' hx' hm' ((ht.2.2 i).mpr a.property) ((ht.2.2 j).mpr b.property)
    (fun e ↦ hne (congrArg Subtype.val (m.e.injective (Subtype.ext e)))) pr _ ((ht.2.2 t).mpr ht'))

end RemovalRay

end GroupOptimization.TrimodularIP.Caps
