import GeneralDeltaChallenges.AstraRegularGeelen
import GeneralDeltaIP.AstraRegular.GSnap

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

theorem apart_inj (h : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {i j : I} {x : V} (hi : x ∈ C i) (hj : x ∈ C j) : i = j :=
  by_contra fun ne ↦ Set.disjoint_left.mp (h ne) hi hj

theorem Links.exactSet [Finite I] [Finite Γ] (h : Links G p C R L)
    (sep : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    ∃ S ⊆ R, Links G p C S L ∧ S.ncard = Nat.card I * (Nat.card I - 1) * Nat.card L := by
  let ι : Type := (Σ i : I, {j : I // j ≠ i}) × L
  have each (a : ι) : ∃ e ∈ R, G.tail e ∈ C a.1.1 ∧ G.head e ∈ C a.1.2.val ∧
      G.label p e = a.2.val := h _ _ a.1.2.property.symm _ a.2.property
  choose f hf left right val using each
  have inj : Function.Injective f := by
    rintro a b e
    have x := apart_inj sep (left a) (show G.tail (f a) ∈ C b.1.1 by rw [e]; exact left b)
    have y := apart_inj sep (right a) (show G.head (f a) ∈ C b.1.2.val by rw [e]; exact right b)
    have z := Subtype.ext (show a.2.val = b.2.val by rw [← val a,e,val b])
    rcases a with ⟨⟨i,j⟩,a⟩
    rcases b with ⟨⟨u,v⟩,b⟩
    change i = u at x
    subst u
    exact Prod.ext (congrArg (Sigma.mk i) (Subtype.ext y)) z
  refine ⟨Set.range f,Set.range_subset_iff.mpr hf,?_,?_⟩
  · intro i j ne b hb
    let a : ι := (⟨i,j,ne.symm⟩,⟨b,hb⟩)
    exact ⟨f a,Set.mem_range_self a,left a,right a,val a⟩
  · let _ := Fintype.ofFinite I
    have card (i : I) : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
      rw [Fintype.card_subtype_compl (fun j ↦ j = i)]
      simp
    rw [Set.ncard_range_of_injective inj,Nat.card_prod]
    congr 1
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.card_eq_fintype_card]
    simp [card]

theorem Links.minor [Finite Γ] {n : ℕ} {B : Fin n → Set V} (h : Links G p B R L)
    (br : Branches (G.net p).zeros B) : ∃ S ⊆ R, Clique G L n S := by
  obtain ⟨S,sub,c,size⟩ := h.exactSet br.apart
  exact ⟨S,sub,p,B,br,c,by simpa using size⟩

theorem Links.model (h : Links G p C R L) (br : Branches (G.net p).zeros C) :
    Model (G.net p) C := by
  refine ⟨br.active,br.apart,br.conn,?_⟩
  intro i j ne
  obtain ⟨e,_,ht,hh,he⟩ := h i j ne _ L.zero_mem
  exact ⟨_,ht,_,hh,fun eq ↦ ne (apart_inj br.apart ht (eq.symm ▸ hh)),e,.inl ⟨rfl,rfl,he⟩⟩

theorem Links.reindex {J : Type} (h : Links G p C R L) (f : J ↪ I) :
    Links G p (C ∘ f) R L := fun _ _ e ↦ h _ _ (f.injective.ne e)

theorem Branches.reindex {J : Type} {N : Net Γ V} (h : Branches N C) (f : J ↪ I) :
    Branches N (C ∘ f) :=
  ⟨fun _ ↦ h.active _, fun _ _ e ↦ h.apart (f.injective.ne e),fun _ ↦ h.conn _⟩

theorem Branches.twins {B : I × Bool → Set V} (h : Branches (G.net p).zeros B)
    (l : Links G p B R L) :
    ∃ r, Rooted (G.net p) (fun i ↦ B (i,false) ∪ B (i,true)) r ∧
      Links G p (fun i ↦ B (i,false) ∪ B (i,true)) R L := by
  obtain ⟨r,hr⟩ := twinBranches _ _ (l.model h)
  refine ⟨r,hr,?_⟩
  intro i j ne b hb
  obtain ⟨e,mem,ht,hh,val⟩ := l (i,false) (j,false) (by simp [ne]) b hb
  exact ⟨e,mem,.inl ht,.inl hh,val⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
