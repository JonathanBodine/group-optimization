import TrimodularIP.Caps.NoMark
import TrimodularIP.Caps.Average

/-! # Label constraints on a marked triple (Claim 7.H) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}

variable {L : ι → Finset ι} {C : Finset ι} {a b e l : ι}

/-- Witness data before we know the universal sets are hit sets. -/
structure PairLabels (h : LocalData D F γ I) (C : Finset ι) (L : ι → Finset ι) : Prop where
  core : Cap h C
  size : 5 ≤ C.card
  nonempty : ∀ x ∈ I, (L x).Nonempty
  inside : ∀ x ∈ I, L x ⊆ C
  small : ∀ x ∈ I, (L x).card ≤ 2
  self : ∀ i ∈ C, L i = {i}
  witness : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∃ r, Free D I (centered F r) ∧
    ∀ x ∈ I, Through D F I r x ↔ i ∈ L x ∨ j ∈ L x

theorem PairLabels.includeEither (A : PairLabels h C L) (hx : Excludes D F γ)
    (ha : a ∈ I) (hb : b ∈ I) (he : e ∈ I) (hm : Marked D I {a,b,e}) :
    L a ⊆ L e ∨ L b ⊆ L e := by
  by_contra! hn
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn.1
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hn.2
  have hci := A.inside _ ha hi
  obtain ⟨k,hck,hik,hk',hk⟩ : ∃ k ∈ C, i ≠ k ∧ k ∉ L e ∧ (i ∈ L b ∨ k ∈ L b) := by
    by_cases hne : i = j
    · subst j
      have hlt : (insert i (L e)).card < C.card := by
        have := card_insert_le i (L e)
        have := A.size
        have := A.small _ he
        omega
      obtain ⟨k,hk,hk'⟩ := exists_mem_notMem_of_card_lt_card hlt
      simp only [mem_insert,not_or] at hk'
      exact ⟨k,hk,Ne.symm hk'.1,hk'.2,Or.inl hj⟩
    exact ⟨j,A.inside _ hb hj,hne,hj',Or.inr hj⟩
  obtain ⟨r,fr,hr⟩ := A.witness i hci k hck hik
  have hu := spans_single h (no_two h hx) fr ((hr _ ha).mpr (.inl hi)) ((hr _ hb).mpr hk)
  exact ((hr _ he).mp (hu.2.2 _ hm)).elim hi' hk'

omit [Fintype ι] in
theorem sandwichThree {A B E : Finset ι}
    (ha : B ⊆ A ∨ E ⊆ A) (hb : A ⊆ B ∨ E ⊆ B) (he : A ⊆ E ∨ B ⊆ E) :
    (A = B ∧ B ⊆ E) ∨ (A = E ∧ E ⊆ B) ∨ (B = E ∧ E ⊆ A) := by
  rcases ha with h|h
  · rcases hb with f|f
    · exact .inl ⟨Subset.antisymm f h,he.elim (fun g ↦ h.trans g) id⟩
    exact .inr (.inr ⟨Subset.antisymm (he.elim (fun g ↦ h.trans g) id) f,f.trans h⟩)
  rcases he with f|f
  · exact .inr (.inl ⟨Subset.antisymm f h,hb.elim (fun g ↦ h.trans g) id⟩)
  exact .inr (.inr ⟨Subset.antisymm f (hb.elim (fun g ↦ h.trans g) id),h⟩)

theorem PairLabels.extremes (A : PairLabels h C L) (hx : Excludes D F γ)
    (ht : T ⊆ I) (hm : Marked D I T) :
    ∃ a ∈ T, ∃ b ∈ T, ∀ x ∈ T, L a ⊆ L x ∧ L x ⊆ L b := by
  obtain ⟨a,b,e,_,_,_,rfl⟩ := card_eq_three.mp hm.1
  have ha := ht (show a ∈ ({a,b,e} : Finset ι) by simp)
  have hb := ht (show b ∈ ({a,b,e} : Finset ι) by simp)
  have he := ht (show e ∈ ({a,b,e} : Finset ι) by simp)
  have u := A.includeEither hx hb he ha (by rwa [show ({b,e,a} : Finset ι) = {a,b,e} by
    ext; simp; tauto])
  have v := A.includeEither hx ha he hb (by rwa [show ({a,e,b} : Finset ι) = {a,b,e} by
    ext; simp; tauto])
  rcases sandwichThree u v (A.includeEither hx ha hb he hm) with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨b,by simp,e,by simp,by simp [h1,h2]⟩
  · exact ⟨e,by simp,b,by simp,by simp [h1,h2]⟩
  · exact ⟨e,by simp,a,by simp,by simp [h1,h2]⟩

theorem PairLabels.noMarks (A : PairLabels h C L) (hx : Excludes D F γ) :
    TripleFree D I I := by
  intro T ht hm
  obtain ⟨a,ha,b,hb,he⟩ := A.extremes hx ht hm
  obtain ⟨i,hi⟩ := A.nonempty a (ht ha)
  have hci := A.inside _ (ht ha) hi
  have hib := (he b hb).1 hi
  obtain ⟨k,hk,hkb⟩ := exists_mem_notMem_of_card_lt_card
    ((A.small _ (ht hb)).trans_lt (lt_of_lt_of_le (by decide) A.size))
  have hlt : (insert k (L b)).card < C.card := by
    have := A.small _ (ht hb)
    have := A.size
    have := card_insert_le k (L b)
    omega
  obtain ⟨l,hl,hlb⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,not_or] at hlb
  have hik : i ≠ k := by rintro rfl;exact hkb hib
  have hil : i ≠ l := by rintro rfl;exact hlb.2 hib
  have hk' : k ∉ T := fun h ↦ hkb ((he k h).2 (by rw [A.self _ hk];simp))
  have hkI := A.core.inside hk
  obtain ⟨r,fr,hr⟩ := A.witness _ hci _ hk hik
  obtain ⟨s,fs,hs⟩ := A.witness _ hk _ hl (Ne.symm hlb.1)
  obtain ⟨t,ft,ht'⟩ := A.witness _ hci _ hl hil
  refine markedConflict h hx hm ht hkI hk' fr fs ((hr _ hkI).mpr (by simp [A.self _ hk]))
    ((hs _ hkI).mpr (by simp [A.self _ hk])) (fun x h ↦ (hr _ (ht h)).mpr (.inl ((he x h).1 hi)))
    (fun x h h' ↦ ((hs _ (ht h)).mp h').elim
      (fun p ↦ hkb ((he x h).2 p)) (fun p ↦ hlb.2 ((he x h).2 p))) ?_
  intro x hxx hmark
  have hc : (T.erase x).card = 2 := by rw [card_erase_of_mem hxx,hm.1]
  obtain ⟨j,m,_,heq⟩ := card_eq_two.mp hc
  have hT : ({j,m} : Finset ι) ⊆ T := by rw [← heq]; exact erase_subset _ _
  have hu (y) (hy : y ∈ T) := (ht' y (ht hy)).mpr (.inl ((he y hy).1 hi))
  have hf := spans_single h (no_two h hx) ft (hu j (hT (by simp))) (hu m (hT (by simp)))
  have hm' : Marked D I {j,m,k} := by
    rw [heq] at hmark
    rwa [show ({j,m,k} : Finset ι) = {k,j,m} by ext; simp; tauto]
  have hv := (ht' k hkI).mp (hf.2.2 _ hm')
  simp [A.self _ hk,hik,hlb.1] at hv

theorem PairLabels.labels (A : PairLabels h C L) (hx : Excludes D F γ) : Labels h C L := by
  refine ⟨A.core,A.size,?_,fun i hi ↦ by rw [A.self _ hi];simp,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := A.nonempty x hx
    exact ⟨i,A.inside x hx hi,hi⟩
  intro i hi j hj hij
  obtain ⟨r,fr,hr⟩ := A.witness _ hi _ hj hij
  apply ((A.noMarks hx).mono (filter_subset _ _)).hit h hx (filter_subset _ _)
  refine ⟨r,fr,fun x hu ↦ (hr x (mem_filter.mp hu).1).mpr ?_⟩
  simpa using (mem_filter.mp hu).2

theorem PairLabels.bound (A : PairLabels h C L) {μ} (G : Global h μ) : wt D I μ ≤ 7/2 :=
  (A.labels G.excludes).bound G

end GroupOptimization.TrimodularIP.Caps
