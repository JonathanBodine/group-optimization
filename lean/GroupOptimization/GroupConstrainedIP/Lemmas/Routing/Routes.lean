import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Exchange
import GroupOptimization.GroupConstrainedIP.Lemmas.LinkageData

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} {D : GainMultidigraph V E G} {U : Region V E} {A B C J : Finset V}
  {T : Finset E}

structure Flow (D : GainMultidigraph V E G) (A B : Finset V) (T : Finset E) : Prop where
  tail : Set.InjOn D.tail T
  head : Set.InjOn D.head T
  out : Disjoint (T.image D.tail) B
  inp : Disjoint (T.image D.head) A
  balanced : T.image D.tail ∪ B = T.image D.head ∪ A

variable [AddCommGroup G] {g : E → G} {x y : G}

def Route (D : GainMultidigraph V E G) (U : Region V E) (g : E → G)
    (A B : Finset V) (x : G) :=
  ∃ T : Finset E, (∀ e ∈ T, e ∈ U.edges) ∧ Flow D A B T ∧ (∑ e ∈ T, g e) = x

variable [Fintype V]

private def Match (D : GainMultidigraph V E G) (U : Region V E)
    (A B : Finset V) (S : Finset (V ⊕ E)) :=
  (∀ e, .inr e ∈ S → e ∈ U.edges) ∧
  Set.InjOn (Sum.elim id D.head) S ∧ Set.InjOn (Sum.elim id D.tail) S ∧
  S.image (Sum.elim id D.head) = Aᶜ ∧ S.image (Sum.elim id D.tail) = Bᶜ

private def price (g : E → G) : V ⊕ E → G := Sum.elim (fun _ ↦ 0) g

omit [Fintype V] in
private theorem injOn_disjSum {E' : Type*} {f : E → V} {g : E' → V} {s : Finset E} {t : Finset E'}
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) (hd : Disjoint (s.image f) (t.image g)) :
    Set.InjOn (Sum.elim f g) (s.disjSum t) := by
  classical
  rintro (e | e) he (e' | e') he' h <;> simp at he he' h ⊢
  · exact hf he he' h
  · exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem _ he)
      (h ▸ Finset.mem_image_of_mem _ he')
  · exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem _ he')
      (h ▸ Finset.mem_image_of_mem _ he)
  · exact hg he he' h

omit [Fintype V] in
private theorem image_disjSum {E' : Type*} (f : E → V) (g : E' → V) (s : Finset E) (t : Finset E') :
    (s.disjSum t).image (Sum.elim f g) = s.image f ∪ t.image g := by
  classical
  ext v
  simp [Finset.mem_image, Sum.exists]

private theorem match_side (s : Finset V) (t : Finset E) (h : E → V) :
    ((Set.InjOn (Sum.elim id h) (↑(s.disjSum t))) ∧
      (s.disjSum t).image (Sum.elim id h) = Aᶜ) ↔
      Set.InjOn h t ∧ Disjoint (t.image h) A ∧ s = (t.image h ∪ A)ᶜ := by
  rw [image_disjSum,image_id]
  constructor
  · rintro ⟨hi,he⟩
    have apart (v) (hv : v ∈ s) (ht : v ∈ t.image h) : False := by
      obtain ⟨e,hk,rfl⟩ := mem_image.mp ht
      exact Sum.inl_ne_inr (hi (x₁ := .inl (h e)) (x₂ := .inr e) (by simpa) (by simpa) rfl)
    refine ⟨fun i hi' j hj h' ↦ Sum.inr.inj
      (hi (x₁ := .inr i) (x₂ := .inr j) (by simpa) (by simpa) h'),?_,?_⟩
    · exact disjoint_left.mpr fun v hv ha ↦
        (mem_compl.mp (he ▸ mem_union_right s hv)) ha
    ext v
    have e := Finset.ext_iff.mp he v
    have := apart v
    simp only [mem_union,mem_compl] at e ⊢
    tauto
  rintro ⟨ht,hd,rfl⟩
  refine ⟨injOn_disjSum Function.injective_id.injOn ht ?_,?_⟩
  · rw [image_id]
    exact disjoint_left.mpr fun _ hx hy ↦ (mem_compl.mp hx) (mem_union_left _ hy)
  ext i
  have h : i ∈ t.image h → i ∉ A := fun hx ↦ disjoint_left.mp hd hx
  simp only [mem_union,mem_compl]
  tauto

private theorem equivalent : Route D U g A B x ↔
    ∃ S : Finset (V ⊕ E), Match D U A B S ∧ (∑ i ∈ S, price g i) = x := by
  have one (s : Finset V) (t : Finset E) :
      (∑ i ∈ s.disjSum t, price g i) = ∑ e ∈ t, g e := by simp [sum_disjSum,price]
  constructor
  · rintro ⟨T,sub,h,rfl⟩
    let s := (T.image D.tail ∪ B)ᶜ
    obtain ⟨ih,eh⟩ := (match_side s T D.head (A := A)).mpr
      ⟨h.head,h.inp,congrArg (fun X : Finset V ↦ Xᶜ) h.balanced⟩
    obtain ⟨it,et⟩ := (match_side s T D.tail (A := B)).mpr ⟨h.tail,h.out,rfl⟩
    exact ⟨_,⟨fun e he ↦ sub e (by simpa using he),ih,it,eh,et⟩,one s T⟩
  rintro ⟨S,h,rfl⟩
  rw [← S.toLeft_disjSum_toRight] at h ⊢
  obtain ⟨sub,ih,it,eh,et⟩ := h
  obtain ⟨hh,hi,h1⟩ := (match_side ..).mp ⟨ih,eh⟩
  obtain ⟨ht,ho,h2⟩ := (match_side ..).mp ⟨it,et⟩
  exact ⟨S.toRight,fun i hi ↦ sub _ (by simpa using hi),⟨ht,hh,ho,hi,compl_injective (h2.symm.trans h1)⟩,
    (one ..).symm⟩

private theorem complementInsert (s : Finset V) (i : V) : (insert i s)ᶜ = (sᶜ).erase i := by
  ext j; simp [not_or]

private theorem complementErase {s : Finset V} {i : V} (hi : i ∈ s) :
    (s.erase i)ᶜ = insert i sᶜ := by
  ext j
  by_cases e : j = i <;> simp [e]

theorem switch (h : Route D U g A B x) (h' : Route D U g C J y)
    (sub : A ⊆ C) {i : V} (hi : i ∈ C \ A) :
    ∃ j ∈ J \ B, ∃ a b, Route D U g (insert i A) (insert j B) a ∧
      Route D U g (C.erase i) (J.erase j) b ∧ a + b = x + y := by
  obtain ⟨S,⟨hs,ih,it,eh,et⟩,rfl⟩ := equivalent.mp h
  obtain ⟨T,⟨ht,jh,jt,fh,ft⟩,rfl⟩ := equivalent.mp h'
  obtain ⟨hc,ha⟩ := mem_sdiff.mp hi
  obtain ⟨j,hj,hn,X,Y,hX,hY,xh,xt,yh,yt,x1,x2,y1,y2,he⟩ :=
    exchange _ _ (price g) ih it jh jt (by rw [eh,fh];exact compl_le_compl sub)
      (a := i) (by rwa [eh,mem_compl]) (by simpa [fh])
  rw [et,mem_compl] at hj
  have hj' : j ∈ J := by simpa [ft] using hn
  have keep (e) (he : Sum.inr e ∈ S ∪ T) := (mem_union.mp he).elim (hs e) (ht e)
  refine ⟨j,mem_sdiff.mpr ⟨hj',hj⟩,_,_,equivalent.mpr ⟨X,⟨fun e h ↦ keep e (hX h),
      xh,xt,?_,?_⟩,rfl⟩,equivalent.mpr ⟨Y,⟨fun e h ↦ keep e (hY h),
      yh,yt,?_,?_⟩,rfl⟩,he⟩
  · rw [x1,eh,complementInsert]
  · rw [x2,et,complementInsert]
  · rw [y1,fh,complementErase hc]
  · rw [y2,ft,complementErase hj']

end GroupOptimization.GroupConstrainedIP.Routing
