import GeneralDeltaIP.CliqueArrange.Basic

/-! # Choosing ordinary roots for the three kinds of reserved branches -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Placing

open Signed Routing Function
open scoped Classical

variable {M E K : Type} [Fintype E] [Fintype M] {T : E → Set M} {A B : Set (M ⊕ E)}
    {R : Set M} {q : K → E} {m : ℕ}

theorem roots (many : 5 ≤ m) (cut : Cut (stars T) A B) (sep : A ∩ B ⊆ Sum.inl '' R)
    (small : ∀ i, (T i).ncard ≤ 3) (sub : ∀ i, T i ⊆ R)
    (res : Reserved (outside (stars T) A) (A ∩ B) (fun k ↦ Sum.inr (q k)) m) :
    ∃ (r : (↥(A ∩ B) ⊕ K ⊕ Fin m) → M) (L : (↥(A ∩ B) ⊕ K ⊕ Fin m) → Set (M ⊕ E)),
      Full (stars (upper T (interior T A) q)) L ∧
      (∀ i, Sum.inl (r i) ∈ L i) ∧ (∀ i, r i ∈ R) ∧
      (∀ s : ↥(A ∩ B), s.val = Sum.inl (r (.inl s))) ∧
      (∀ k, r (.inr (.inl k)) ∈ T (q k)) ∧
      ∀ i : Fin m, Sum.inl (r (.inr (.inr i))) ∉ A := by
  obtain ⟨L,full,avoid,boundary,neighbor⟩ := res
  have fit := transfer cut sep full avoid
  choose a amem aval using fun s : ↥(A ∩ B) ↦ sep s.property
  have marked (k : K) : ∃ v ∈ T (q k), Sum.inl v ∈ L (.inr (.inl k)) := by
    obtain ⟨v|c,hv,_,edge,_⟩ := neighbor k
    · exact ⟨v,edge.1,hv⟩
    exact False.elim edge
  choose b bmem bval using marked
  let spare : Fin m → ↥(A ∩ B) ⊕ K ⊕ Fin m := fun i ↦ .inr (.inr i)
  have inj : Injective spare := fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
  have main : Full (stars (upper T (interior T A) q)) (L ∘ spare) :=
    ⟨fun i ↦ fit.1 _,fun _ _ ne ↦ fit.2.1 (inj.ne ne),fun i ↦ fit.2.2.1 _,
      fun _ _ ne ↦ fit.2.2.2 _ _ (inj.ne ne)⟩
  have low (c : E) : (upper T (interior T A) q c).ncard ≤ 3 := by
    unfold upper
    split
    · simp
    exact small c
  choose u umem using touchesOrdinary _ _ low many main
  have live (i : Fin m) : ∃ c ∉ interior T A, u i ∈ T c := by
    let j : Fin m := ⟨0,by omega⟩
    let l : Fin m := ⟨1,by omega⟩
    by_cases h : i = j
    · exact incident main i l (by rw [h]; simp [j,l]) _ (umem i)
    exact incident main i j h _ (umem i)
  refine ⟨Sum.elim a (Sum.elim b u),L,fit,?_,?_,fun s ↦ (aval s).symm,bmem,?_⟩
  · rintro (s|k|i)
    · exact (aval s).symm ▸ boundary s
    · exact bval k
    exact umem i
  · rintro (s|k|i)
    · exact amem s
    · exact sub _ (bmem k)
    obtain ⟨c,_,hc⟩ := live i
    exact sub c hc
  intro i hit
  obtain ⟨c,off,hc⟩ := live i
  let s : ↥(A ∩ B) := ⟨Sum.inl (u i),border cut c off _ hc hit⟩
  exact Set.disjoint_left.mp (fit.2.1 (show Sum.inl s ≠ spare i from Sum.inl_ne_inr))
    (boundary s) (umem i)

end GroupOptimization.GeneralDeltaIP.Clique.Placing
