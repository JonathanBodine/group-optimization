import GeneralDeltaChallenges.CliqueVisible
import GeneralDeltaIP.CliqueInner.Basic
import GeneralDeltaIP.SignedEars.Basic

/-! # Relabelling active centers in a clique model -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Signed

private theorem image_connected {V W : Type} {G : Net V} {H : Net W} {S : Set V}
    (f : V → W) (edge : ∀ ⦃x y a⦄, G.adj x y a → H.adj (f x) (f y) a)
    (conn : Connected G S) : Connected H (f '' S) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have reach := (conn x hx y hy).reaches
  clear hy
  induction reach with
  | refl => exact Signed.Joined.refl (Set.mem_image_of_mem f hx)
  | tail _ step ih =>
    obtain ⟨⟨_,adj⟩,mem⟩ := step
    exact ih.extend (edge adj) (Set.mem_image_of_mem f mem)

theorem transferBranches : TransferBranches := by
  intro E M n T H L rep full ordinary
  obtain ⟨φ,inj,includeT⟩ := rep
  let f : M ⊕ E → M ⊕ E := Sum.map id φ
  have edge : ∀ ⦃x y a⦄, (stars T).adj x y a → (stars H).adj (f x) (f y) a := by
    rintro (x|i) (y|j) a h
    · exact False.elim h
    · exact ⟨includeT j ⟨x,h.1⟩ h.1,trivial⟩
    · exact ⟨includeT i ⟨y,h.1⟩ h.1,trivial⟩
    exact False.elim h
  have active (i : Fin n) (u : E) (mem : Sum.inr u ∈ L i) : (T u).Nonempty := by
    obtain ⟨x,hx⟩ := ordinary i
    obtain ⟨_,_,_,path⟩ := full.2.2.1 i _ mem _ hx
    obtain ⟨v,hv,_⟩ := Interior.contact path Sum.inr_ne_inl
    exact ⟨v,hv⟩
  have unique (i j : Fin n) (x y : M ⊕ E) (hx : x ∈ L i) (hy : y ∈ L j)
      (same : f x = f y) : x = y := by
    cases x with
    | inl u =>
      cases y with
      | inl => simpa [f] using same
      | inr => simp [f] at same
    | inr u =>
      cases y with
      | inl => simp [f] at same
      | inr v =>
        exact congrArg Sum.inr (inj (active i u hx) (active j v hy) (Sum.inr.inj same))
  refine ⟨fun i ↦ f '' L i,⟨fun i ↦ (full.1 i).image f,?_,
    fun i ↦ image_connected f edge (full.2.2.1 i),?_⟩,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,same⟩
    exact Set.disjoint_left.mp (full.2.1 ne) hx ((unique j i y x hy hx same) ▸ hy)
  · intro i j ne
    obtain ⟨a,x,hx,y,hy,adj⟩ := full.2.2.2 i j ne
    exact ⟨a,_,Set.mem_image_of_mem f hx,_,Set.mem_image_of_mem f hy,edge adj⟩
  intro i x
  constructor
  · rintro ⟨y|u,mem,eq⟩
    · exact (show y = x from Sum.inl.inj eq) ▸ mem
    exact False.elim (Sum.inr_ne_inl eq)
  exact fun hx ↦ ⟨_,hx,rfl⟩

end GroupOptimization.GeneralDeltaIP.Clique
