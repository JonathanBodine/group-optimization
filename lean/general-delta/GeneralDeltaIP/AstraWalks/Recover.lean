import GeneralDeltaIP.AstraWalks.Slots

/-! # Every supported permutation gives an order-n linkage at no extra cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

variable [Fintype V]

theorem recover (H : Digraph (State V)) {σ : Aug V n → Aug V n} (bij : Function.Bijective σ)
    (ok : ∀ a, Permit D S a (σ a)) :
    ∃ L : Linkage D n, L.starts ⊆ S ∧ L.ends ⊆ S.image mate ∧
      weight H L ≤ ∑ a, price H a (σ a) := by
  have begins (j : Fin n) : ∃ x ∈ S, σ (.inr j) = .inl (mate x) := by
    have k := ok (.inr j)
    cases e : σ (.inr j) with
    | inr => rw [e,Permit] at k; contradiction
    | inl x =>
      rw [e,Permit] at k
      obtain ⟨v,hv,rfl⟩ := mem_image.mp k
      exact ⟨_,hv,rfl⟩
  have ends (j : Fin n) : ∃ x ∈ S.image mate, σ (.inl x) = .inr j := by
    obtain ⟨a,e⟩ := bij.2 (.inr j)
    have k := ok a
    cases a with
    | inr => rw [e,Permit] at k; contradiction
    | inl x =>
      rw [e,Permit] at k
      exact ⟨_,k,e⟩
  choose a ha start using begins
  choose b hb stop using ends
  let A := univ.image a
  let B := univ.image b
  have ia : Function.Injective a := fun i j h ↦
    Sum.inr.inj (bij.1 (by rw [start,start,h]))
  have card : A.card = n := by simp [A,card_image_of_injective _ ia]
  have sub : A ⊆ S := image_subset_iff.mpr fun i _ ↦ ha i
  have sub' : B ⊆ S.image mate := image_subset_iff.mpr fun i _ ↦ hb i
  let g (x : State V) := (σ (.inl x)).elim mate (fun _ ↦ x)
  have eq (x) (m : x ∉ B) : σ (.inl x) = .inl (mate (g x)) := by
    unfold g
    cases e : σ (.inl x) with
    | inl y => simp [mate_twice]
    | inr j =>
      have same : b j = x := Sum.inl.inj (bij.1 ((stop j).trans e.symm))
      exact (m (mem_image.mpr ⟨j,mem_univ _,same⟩)).elim
  let K : Digraph (State V) := ⟨fun x y ↦ D.Adj x y ∧ σ (.inl x) = .inl (mate y)⟩
  have links : ∃ L : Linkage K A.card, L.starts ⊆ A ∧ L.ends ⊆ B := by
    apply ExtractPorts.linkage g
    · intro x hx y hy same
      exact Sum.inl.inj (bij.1 (by rw [eq x hx,eq y hy,same]))
    · intro x hx m
      obtain ⟨j,_,e⟩ := mem_image.mp m
      have h : (Sum.inr j : Aug V n) = .inl x := bij.1 (by rw [start,eq x hx,e])
      contradiction
    intro x hx
    have h := ok (.inl x)
    rw [eq x hx,Permit] at h
    rcases h with h|h
    · exact .inl (mate_inj h.symm)
    exact .inr ⟨by simpa only [mate_twice] using h,eq x hx⟩
  have small : B.card ≤ A.card := card_image_le.trans (by rw [card_univ,Fintype.card_fin,card])
  have result := ExtractPorts.lift (D := D) links small (fun _ _ e ↦ e.1)
  rw [card] at result
  obtain ⟨L,l,r,k⟩ := result
  refine ⟨L,l.subset.trans sub,r.subset.trans sub',?_⟩
  rw [weight,price_sum]
  apply sum_le_sum
  intro x _
  split
  · next hit =>
    obtain ⟨y,h,no⟩ := hit
    rw [(k h).2,price,Prices.charged (LinkCover.next_of_arc h).2 no]
  exact price_nn _ _ _

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
