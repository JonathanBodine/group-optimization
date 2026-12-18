import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Crop

/-!
# Lifting paths and joining linkages through disjoint strong sets
-/

noncomputable section

namespace GroupOptimization.GroupConstrainedIP.Location

open GainGraphs DirectedPaths Residual Finset
open scoped Classical

variable {V E U F : Type} {D : GainMultidigraph V E Unit} {H : GainMultidigraph U F Unit}
variable {π : V → U} {r : ℕ}

structure Bundle (D : GainMultidigraph V E Unit) (H : GainMultidigraph U F Unit) (π : V → U) : Prop where
  onto : Function.Surjective π
  inside : ∀ x y, π x = π y → ∃ P : DirPath D.digraph,
    P.start = x ∧ P.finish = y ∧ ∀ z ∈ P.verts, π z = π x
  between : ∀ a b, H.digraph.Adj a b → ∃ x y, π x = a ∧ π y = b ∧ D.digraph.Adj x y

namespace Bundle

variable [Fintype V] (h : Bundle D H π)
include h

theorem expand (P : ArcPath H) (x y : V) (hx : π x = P.start) (hy : π y = P.finish) :
    ∃ Q : ArcPath D, Q.start = x ∧ Q.finish = y ∧ ∀ z ∈ Q.toWalk.verts, π z ∈ P.toWalk.verts := by
  let S := univ.filter fun z ↦ π z ∉ P.toWalk.verts
  have free (z : V) (hz : π z ∈ P.toWalk.verts) : z ∉ S :=
    fun hv ↦ (mem_filter.mp hv).2 hz
  have move (v w : V) (hv : π v ∈ P.toWalk.verts) (e : π v = π w) :
      WalkAvoiding D.digraph v w S := by
    obtain ⟨R,hs,ht,hr⟩ := h.inside v w e
    exact ⟨_,hs,ht,fun z hz ↦ free z ((hr z hz).symm ▸ hv)⟩
  let step (a b : U) := H.digraph.Adj a b ∧ a ∈ P.toWalk.verts ∧ b ∈ P.toWalk.verts
  have chain : P.toWalk.verts.IsChain step := by
    apply List.isChain_iff_getElem.mpr
    intro j hj
    exact ⟨List.isChain_iff_getElem.mp (projectPath P).chain j hj,List.getElem_mem _,List.getElem_mem _⟩
  have route : WalkAvoiding D.digraph x y S := by
    refine chain.induction (fun b ↦ ∀ z, π z = b → WalkAvoiding D.digraph x z S)
      _ ?_ ?_ P.finish (finish_mem_verts _) y hy
    · intro a b e ih z hz
      obtain ⟨u,v,hu,hv,adj⟩ := h.between a b e.1
      have hm : π u ∈ P.toWalk.verts := hu.symm ▸ e.2.1
      have hn : π v ∈ P.toWalk.verts := hv.symm ▸ e.2.2
      exact through (through (ih u hu) (edge adj (free u hm) (free v hn)))
        (move v z hn (hv.trans hz.symm))
    · intro _ z hz
      exact move x z (hx.symm ▸ start_mem_verts _) (hx.trans hz.symm)
  obtain ⟨R,hs,ht,hv⟩ := walkAvoiding_simple route
  obtain ⟨Q,hx,hy,he⟩ := walkOfPath R
  refine ⟨Q,hx.trans hs,hy.trans ht,?_⟩
  intro z hz
  by_contra hn
  exact hv z (he ▸ hz) (mem_filter.mpr ⟨mem_univ _,hn⟩)

theorem bridge (P : ArcPath H) (hne : P.start ≠ P.finish) :
    ∃ Q : ArcPath D, π Q.start = P.start ∧ π Q.finish = P.finish ∧
      (∀ z ∈ Q.toWalk.verts, π z ∈ P.toWalk.verts) ∧
      ∀ z ∈ Q.toWalk.verts.tail.dropLast, π z ∈ P.toWalk.verts.tail.dropLast := by
  obtain ⟨x,hx⟩ := h.onto P.start
  obtain ⟨y,hy⟩ := h.onto P.finish
  obtain ⟨Q,rfl,rfl,hv⟩ := h.expand P x y hx hy
  obtain ⟨R,sub,hs,ht,mid⟩ := shorten Q π (by rwa [hx,hy])
  refine ⟨R,hs.trans hx,ht.trans hy,fun z hz ↦ hv z (sub hz),?_⟩
  intro z hz
  have hmem := hv z (sub (List.mem_of_mem_tail (List.mem_of_mem_dropLast hz)))
  rcases vertexCases P hmem with a|b|c
  · exact ((mid z hz).1 (a.trans hx.symm)).elim
  · exact ((mid z hz).2 (b.trans hy.symm)).elim
  · exact c

omit h [Fintype V] in
theorem makeLinkage (π : V → U) (L : ArcLinkage H r) (Q : Fin r → ArcPath D)
    (hv : ∀ i z, z ∈ (Q i).toWalk.verts → π z ∈ (L.path i).toWalk.verts) :
    Pairwise (fun i j ↦ (Q i).toWalk.verts.Disjoint (Q j).toWalk.verts) :=
  fun i j hij z hi hj ↦ L.disjoint hij (hv i z hi) (hv j z hj)

theorem bridges (L : ArcLinkage H r) (hne : Disjoint L.starts L.ends) :
    ∃ M : ArcLinkage D r, M.starts.image π = L.starts ∧ M.ends.image π = L.ends ∧
      (∀ z, M.UsesVertex z → L.UsesVertex (π z)) ∧
      ∀ i z, z ∈ (M.path i).toWalk.verts.tail.dropLast →
        π z ∈ (L.path i).toWalk.verts.tail.dropLast := by
  choose q hs ht hv hm using fun i ↦ h.bridge (L.path i)
    (fun eq ↦ disjoint_left.mp hne (initial L i) (eq.symm ▸ terminal L i))
  let M : ArcLinkage D r := ⟨q,makeLinkage π L q hv⟩
  refine ⟨M,?_,?_,?_,hm⟩
  · simp only [M,ArcLinkage.starts,image_image,Function.comp_def,hs]
  · simp only [M,ArcLinkage.ends,image_image,Function.comp_def,ht]
  · rintro z ⟨i,hi⟩
    exact ⟨i,hv i z hi⟩

end Bundle

end GroupOptimization.GroupConstrainedIP.Location
