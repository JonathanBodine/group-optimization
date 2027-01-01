import GeneralDeltaIP.Paper3.KpToggleBase

/-!
# Routing one free anchor for each requested candidate
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


variable {V I A : Type} [Fintype V] [Fintype I] [Fintype A]
    {G : Net V} {C : I → Set V} {T : A → Set V} {t : ℕ}

omit [Fintype V] [Fintype I] in
theorem low_up {S : Set V} {n k : ℕ} (h : n ≤ k) (l : Low G C S n) : Low G C S k := by
  obtain ⟨X,Y,en,bound⟩ := l
  exact ⟨X,Y,en,bound.trans h⟩

/-- Extract a free set with one specified mark per request, even when
several requests have the same support. -/
theorem free_marks [Nonempty V] (full : Full G C)
    (space : 2*Fintype.card A < Fintype.card I)
    (high : ∀ a, ¬Low G C (T a) (Fintype.card A)) :
    ∃ f : A → V, Injective f ∧ (∀ i, f i ∈ T i) ∧ Free G C (Set.range f) := by
  have aux (S : Finset A) : ∃ f : A → V, Set.InjOn f ↑S ∧
      (∀ i ∈ S, f i ∈ T i) ∧ Free G C (f '' ↑S) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ Classical.arbitrary V,by simp,by simp,?_⟩
      intro X Y _
      simp
    | @insert a S out ih =>
      obtain ⟨f,inj,hit,free⟩ := ih
      have le : (f '' ↑S).ncard ≤ Fintype.card A := by
        refine (Set.ncard_image_le (s := (↑S : Set A)) (f := f)).trans ?_
        rw [Set.ncard_coe_finset]
        exact Finset.card_le_univ _
      obtain ⟨x,hx,fresh,next⟩ := extendFree G C _ (T a) full free (by omega)
        (fun h ↦ high a (low_up le h))
      let g := update f a x
      have ga : g a = x := update_self _ _ _
      have eq : Set.EqOn g f ↑S := by
        intro i hi
        exact update_of_ne (show i ≠ a from fun e ↦ out (e ▸ hi)) _ _
      have image : g '' ↑S = f '' ↑S := Set.image_congr fun _ h ↦ eq h
      refine ⟨g,?_,?_,?_⟩
      · rw [Finset.coe_insert,Set.injOn_insert (show a ∉ (↑S : Set A) from out),ga,image]
        exact ⟨eq.injOn_iff.mpr inj,fresh⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|h
        · exact ga.symm ▸ hx
        exact (eq h).symm ▸ hit i h
      rwa [Finset.coe_insert,Set.image_insert_eq,ga,image]
  obtain ⟨f,inj,hit,free⟩ := aux Finset.univ
  rw [Finset.coe_univ,Set.injOn_univ] at inj
  rw [Finset.coe_univ,Set.image_univ] at free
  exact ⟨f,inj,fun i ↦ hit i (Finset.mem_univ i),free⟩

theorem marked_partition (full : Full G C) (conn : Connected G Set.univ)
    (pos : 0 < t) (space : 2*Fintype.card A + t ≤ Fintype.card I)
    (high : ∀ a, ¬Low G C (T a) (Fintype.card A)) :
    ∃ D : (A ⊕ Fin t) → Set V, Full G D ∧ (⋃ i, D i) = Set.univ ∧
      ∀ a, ∃ z ∈ D (.inl a), z ∈ T a := by
  have hI : 0 < Fintype.card I := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hI
  obtain ⟨x,_⟩ := full.1 i
  let _ : Nonempty V := ⟨x⟩
  obtain ⟨f,inj,hit,free⟩ := free_marks full (by omega) high
  have card : (Set.range f).ncard = Fintype.card A := by
    rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  obtain ⟨D,hD,roots⟩ := routeAll G C _ t full free (by omega)
  let e : (A ⊕ Fin t) ≃ (↥(Set.range f) ⊕ Fin t) :=
    Equiv.sumCongr (Equiv.ofInjective f inj) (Equiv.refl _)
  have model : Full G (D ∘ e) :=
    ⟨fun j ↦ hD.1 _,fun _ _ ne ↦ hD.2.1 (e.injective.ne ne),fun j ↦ hD.2.2.1 _,
      fun _ _ ne ↦ hD.2.2.2 _ _ (e.injective.ne ne)⟩
  let _ : Nonempty (A ⊕ Fin t) := ⟨.inr ⟨0,pos⟩⟩
  obtain ⟨L,hL,cover,sub⟩ := extendFull conn model
  exact ⟨L,hL,cover,fun a ↦ ⟨f a,sub (.inl a) (roots (Equiv.ofInjective f inj a)),hit a⟩⟩

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
