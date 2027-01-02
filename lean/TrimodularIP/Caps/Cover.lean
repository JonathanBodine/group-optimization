import TrimodularIP.Caps.Mixed

/-! # Reducing a minimum cover at a site to three rows (Claim 7.G) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}

variable {R : Finset κ} {l : ι}

structure CoverAt (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (l : ι) (R : Finset κ) : Prop where
  free : ∀ r ∈ R, Free D I (centered F r)
  center : ∀ r ∈ R, Through D F I r l
  cover : ∀ i ∈ I, ∃ r ∈ R, Through D F I r i

structure Only (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (R : Finset κ) (r : κ) (i : ι) : Prop where
  inside : i ∈ I
  through : Through D F I r i
  uniqueRow : ∀ t ∈ R, Through D F I t i → t = r

omit [Fintype κ] in
theorem Only.ne (hi : Only D F I R r i) (hj : Only D F I R s j) (hs : s ∈ R)
    (hrs : r ≠ s) : i ≠ j := by
  rintro rfl
  exact hrs (hi.uniqueRow _ hs hj.through).symm

theorem coverExists (h : LocalData D F γ I) (hc : Complete h) (hl : l ∈ I)
    (hn : 1 < I.card) : ∃ R, CoverAt D F I l R := by
  let R := univ.filter fun r ↦ Free D I (centered F r) ∧ Through D F I r l
  refine ⟨R,fun _ hr ↦ (mem_filter.mp hr).2.1,fun _ hr ↦ (mem_filter.mp hr).2.2,?_⟩
  intro i hi
  have hh : Hit h {l,i} := by
    by_cases he : l = i
    · subst i
      obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card
        (show ({l} : Finset ι).card < I.card by simpa using hn)
      exact (hc _ hl _ ha (Ne.symm (mt mem_singleton.mpr ha'))).mono (by simp)
    exact hc _ hl _ hi he
  obtain ⟨r,hf,hr⟩ := hit_single h hh
  exact ⟨r,mem_filter.mpr ⟨mem_univ _,hf,hr _ (by simp)⟩,hr _ (by simp)⟩

/-- For *any* two rows of a minimum cover with a third row available,
some pair of private leaves is missing its triple with the center.
Otherwise the two rows could be replaced by one. -/
theorem CoverAt.badPair (c : CoverAt D F I l R)
    (h : LocalData D F γ I) (hx : Excludes D F γ) (hl : l ∈ I)
    (hm : ∀ Q, CoverAt D F I l Q → R.card ≤ Q.card)
    (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) (hc : 3 ≤ R.card) :
    ∃ i j, Only D F I R r i ∧ Only D F I R s j ∧ ¬ Hit h {l,i,j} := by
  let Q := (R.erase r).erase s
  have hq : Q.card = R.card - 2 := by
    unfold Q
    rw [card_erase_of_mem (mem_erase.mpr ⟨hrs.symm,hs⟩),
      card_erase_of_mem hr];omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
  have hsub : Q ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  let U := I.filter fun i ↦ ∀ a ∈ Q, ¬ Through D F I a i
  have no : ¬ Single D F I (insert l U) := by
    rintro ⟨b,hb,hu⟩
    have hnew : CoverAt D F I l (insert b Q) := by
      constructor
      · intro r hr'
        rcases mem_insert.mp hr' with rfl|h'
        · exact hb
        exact c.free _ (hsub h')
      · intro r hr'
        rcases mem_insert.mp hr' with rfl|h'
        · exact hu _ (mem_insert_self _ _)
        exact c.center _ (hsub h')
      intro i hi
      by_cases he : ∃ r ∈ Q, Through D F I r i
      · obtain ⟨r,hr,ht⟩ := he
        exact ⟨r,mem_insert_of_mem hr,ht⟩
      push Not at he
      exact ⟨b,mem_insert_self _ _,hu _ (mem_insert_of_mem (mem_filter.mpr ⟨hi,he⟩))⟩
    have := (hm _ hnew).trans (card_insert_le _ _)
    omega
  have pair : ∃ i ∈ U, ∃ j ∈ U, ¬ Single D F I {l,i,j} := by
    by_contra! hp
    apply no
    refine oneThrough h hx (filter_subset _ _) hl (c.free _ (hsub ha)) (c.center _ (hsub ha))
      (fun i hi ↦ (mem_filter.mp hi).2 _ ha) ?_
    intro T ht hc
    interval_cases hc' : T.card
    · rw [card_eq_zero.mp hc']
      exact ⟨a,c.free _ (hsub ha),by simpa [Through] using c.center _ (hsub ha)⟩
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hc'
      have hi := ht (mem_singleton_self i)
      simpa using hp i hi i hi
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp hc'
    exact hp _ (ht (by simp)) _ (ht (by simp))
  obtain ⟨i,hi,j,hj,hn⟩ := pair
  have cover (x) (hx : x ∈ U) : Through D F I r x ∨ Through D F I s x := by
    obtain ⟨t,ht,hx'⟩ := c.cover _ (mem_filter.mp hx).1
    by_cases htr : t = r
    · exact .inl (htr ▸ hx')
    by_cases hts : t = s
    · exact .inr (hts ▸ hx')
    exact ((mem_filter.mp hx).2 _ (mem_erase.mpr ⟨hts,mem_erase.mpr ⟨htr,ht⟩⟩) hx').elim
  have unique (x y) (hx : x ∈ U) (hy : y ∈ U)
      (hxy : ¬ Single D F I {l,x,y}) (hxr : Through D F I r x) :
      Only D F I R r x ∧ Only D F I R s y := by
    have miss {t} (ht : t ∈ R) (htx : Through D F I t x) (hty : Through D F I t y) : False :=
      hxy ⟨t,c.free _ ht,by simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨c.center _ ht,htx,hty⟩⟩
    have hys := (cover _ hy).resolve_left (miss hr hxr)
    refine ⟨⟨(mem_filter.mp hx).1,hxr,?_⟩,⟨(mem_filter.mp hy).1,hys,?_⟩⟩
    · intro t ht htx
      by_contra htr
      have hts : t ≠ s := by rintro rfl;exact miss hs htx hys
      exact (mem_filter.mp hx).2 _ (mem_erase.mpr ⟨hts,mem_erase.mpr ⟨htr,ht⟩⟩) htx
    intro t ht hty
    by_contra hts
    have htr : t ≠ r := by rintro rfl;exact miss hr hxr hty
    exact (mem_filter.mp hy).2 _ (mem_erase.mpr ⟨hts,mem_erase.mpr ⟨htr,ht⟩⟩) hty
  by_cases hir : Through D F I r i
  · exact ⟨i,j,(unique _ _ hi hj hn hir).1,(unique _ _ hi hj hn hir).2,mt (hit_single h) hn⟩
  have his := (cover _ hi).resolve_left hir
  have hjr := (cover _ hj).resolve_right fun hjs ↦ hn ⟨s,c.free _ hs,by
    simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨c.center _ hs,his,hjs⟩⟩
  have hn' : ¬ Single D F I {l,j,i} := by rwa [show ({l,j,i} : Finset ι) = {l,i,j} by ext;simp;tauto]
  exact ⟨j,i,(unique _ _ hj hi hn' hjr).1,(unique _ _ hj hi hn' hjr).2,mt (hit_single h) hn'⟩

end GroupOptimization.TrimodularIP.Caps
