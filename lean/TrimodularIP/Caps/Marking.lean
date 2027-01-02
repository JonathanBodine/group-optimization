import TrimodularIP.Caps.ClassCover
import TrimodularIP.Caps.PairLabels

/-! # Producing all labels and finishing the maximum ordinary case (§7.4) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l a b e g : ι}


/-- The two alternatives for a label use the same incidence test. In the
second case no choice of pair witness can lose the outside site. -/
structure LabelAt (h : LocalData D F γ I) (S : Finset ι) (a : ι) (T : Finset ι) : Prop where
  nonempty : T.Nonempty
  inside : T ⊆ S
  small : T.card ≤ 2
  self : a ∈ S → T = {a}
  test : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (Hit h {a,i,j} ↔ i ∈ T ∨ j ∈ T)
  kind : (∃ i, T = {i} ∧ Tag h S i a) ∨ ForcedPairs h S a

theorem Tag.labelAt (t : Tag h S i a) (A : Core h S) (hc : Complete h) :
    LabelAt h S a {i} := by
  refine ⟨singleton_nonempty _,singleton_subset_iff.mpr t.core,by simp,
    fun ha ↦ by rw [t.eqOfMem A ha],?_,.inl ⟨_,rfl,t⟩⟩
  intro j hj k hk hjk
  simp only [mem_singleton]
  constructor
  · intro hh
    by_contra! hn
    exact t.miss _ hj _ hk hjk hn.1 hn.2 hh
  rintro (rfl|rfl)
  · exact t.hits A hc hk hjk.symm
  rw [show ({a,j,k} : Finset ι) = {a,k,j} by ext;simp;tauto]
  exact t.hits A hc hj hjk

namespace Core

theorem atSite (A : Core h S) (hx : Excludes D F γ) (hc : Complete h)
    (ha : a ∈ I) : ∃ T, LabelAt h S a T := by
  by_cases hn : a ∈ S
  · exact ⟨_,(A.tagSelf hn).labelAt A hc⟩
  rcases A.shape hx hc ha hn with ⟨z,hs⟩|⟨⟨z,w,_,hs⟩,hf⟩
  · have t : Tag h S z.val a := by
      refine ⟨z.property,ha,?_⟩
      intro i hi j hj hij hiz hjz hh
      rcases (hs ⟨i,hi⟩ ⟨j,hj⟩ (mt (congrArg Subtype.val) hij)).mp hh with h|h
      · exact hiz (congrArg Subtype.val h)
      exact hjz (congrArg Subtype.val h)
    exact ⟨_,t.labelAt A hc⟩
  refine ⟨{z.val,w.val},⟨_,mem_insert_self _ _⟩,
    insert_subset z.property (singleton_subset_iff.mpr w.property),
    by simpa using card_insert_le z.val {w.val},fun h ↦ (hn h).elim,?_,.inr hf⟩
  intro i hi j hj hij
  have e := hs ⟨i,hi⟩ ⟨j,hj⟩ (mt (congrArg Subtype.val) hij)
  simp only [hitGraph,Subtype.ext_iff] at e
  simp only [e,mem_insert,mem_singleton]
  tauto

theorem pairLabels (A : Core h S) (hx : Excludes D F γ) (hc : Complete h) :
    ∃ L, PairLabels h S L := by
  have allSites (a) : ∃ T, a ∈ I → LabelAt h S a T := by
    by_cases ha : a ∈ I
    · obtain ⟨T,ht⟩ := A.atSite hx hc ha
      exact ⟨_,fun _ ↦ ht⟩
    exact ⟨∅,fun hu ↦ (ha hu).elim⟩
  choose L hl using allSites
  refine ⟨L,A.ordinary.1,A.large,fun a ha ↦ (hl a ha).nonempty,
    fun a ha ↦ (hl a ha).inside,fun a ha ↦ (hl a ha).small,
    fun i hi ↦ (hl i (A.ordinary.1.inside hi)).self hi,?_⟩
  intro i hi j hj hij
  obtain ⟨r,fr,hr⟩ := A.classUnion hx hc hi hj hij
  have pr : PairRow D F I i j r := ⟨fr,hr _ (mem_union_left _ (groupMem.mpr (A.tagSelf hi))),
    hr _ (mem_union_right _ (groupMem.mpr (A.tagSelf hj)))⟩
  refine ⟨r,fr,fun a ha ↦ ?_⟩
  have test := (hl a ha).test _ hi _ hj hij
  refine ⟨fun hu ↦ test.mp (A.throughHit hx hc ha hi hj pr hu),fun hm ↦ ?_⟩
  rcases (hl a ha).kind with ⟨k,he,hk⟩|hf
  · simp only [he,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact hr _ (mem_union_left _ (groupMem.mpr hk))
    exact hr _ (mem_union_right _ (groupMem.mpr hk))
  exact hf ⟨i,hi⟩ ⟨j,hj⟩ (mt (congrArg Subtype.val) hij) (test.mpr hm) r pr

theorem bound (A : Core h S) {μ} (G : Global h μ) (hc : Complete h) :
    wt D I μ ≤ 7/2 := by
  obtain ⟨_,hl⟩ := A.pairLabels G.excludes hc
  exact hl.bound G

end Core

end GroupOptimization.TrimodularIP.Caps
