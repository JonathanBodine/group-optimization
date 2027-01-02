import TrimodularIP.Caps.Traces

/-! # Stars of pair traces, Claim 7.D -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {α : Type} {v : α → τ} {o : τ} {G : α → α → Prop}
  {i j k l : α}

def Hub (G : α → α → Prop) (i : α) := ∀ j, i ≠ j → G i j

def Star (G : α → α → Prop) (i : α) :=
  ∀ a b, a ≠ b → (G a b ↔ a = i ∨ b = i)

def DoubleStar (G : α → α → Prop) (i j : α) :=
  i ≠ j ∧ ∀ a b, a ≠ b → (G a b ↔ (a = i ∨ b = i) ∨ (a = j ∨ b = j))

def Edgeless (G : α → α → Prop) := ∀ a b, a ≠ b → ¬ G a b

namespace PairTrace

theorem hubOfEdge (h : MassRows D F γ) (hu : Joint D u) (hp : PairTrace F u v o G)
    (hs : SpokeTrace F u v o ∨ NoIsolate G) (hik : i ≠ k) (he : G i k) :
    Hub G i ∨ Hub G k := by
  by_contra! hn
  unfold Hub at hn
  push Not at hn
  obtain ⟨⟨j,hij,hj⟩,⟨l,hkl,hl⟩⟩ := hn
  have hjk : j ≠ k := by rintro rfl; exact hj he
  have hil : i ≠ l := by rintro rfl; exact hl (hp.symm he)
  have hjk' : G j k := by
    by_contra hno
    exact hp.noSingle h hu hs hij.symm hjk hik he (fun hn ↦ hj (hp.symm hn)) hno
  have hil' : G i l := by
    by_contra hno
    exact hp.noSingle h hu hs hil.symm hkl.symm hik he
      (fun hn ↦ hno (hp.symm hn)) (fun hn ↦ hl (hp.symm hn))
  have hjl : j ≠ l := by rintro rfl; exact hj hil'
  exact hp.noTwoParts h hu hij hik hil hjk hjl hkl hj he hil' hjk' hl

theorem starOfUnique (h : MassRows D F γ) (hu : Joint D u) (hp : PairTrace F u v o G)
    (hs : SpokeTrace F u v o ∨ NoIsolate G) (hi : Hub G i)
    (hn : ∀ j, Hub G j → j = i) : Star G i := by
  intro a b hab
  refine ⟨fun he ↦ (hp.hubOfEdge h hu hs hab he).imp (hn _) (hn _),?_⟩
  rintro (rfl|rfl)
  · exact hi _ hab
  · exact hp.symm (hi _ hab.symm)

variable [Fintype α]

/-- First alternative of 7.D. The proof works for any k ≥ 4 with the extra spokes. -/
theorem starsFour (h : MassRows D F γ) (hu : Joint D u) (hp : PairTrace F u v o G)
    (hk : 4 ≤ Fintype.card α) (hs : SpokeTrace F u v o) :
    Edgeless G ∨ ∃ i, Star G i := by
  by_cases hn : Edgeless G
  · exact Or.inl hn
  unfold Edgeless at hn
  push Not at hn
  obtain ⟨a,b,hab,he⟩ := hn
  have ex : ∃ i, Hub G i := by
    rcases hp.hubOfEdge h hu (.inl hs) hab he with ha | hb
    · exact ⟨_,ha⟩
    · exact ⟨_,hb⟩
  obtain ⟨i,hi⟩ := ex
  refine Or.inr ⟨i,hp.starOfUnique h hu (.inl hs) hi (fun j hj ↦ ?_)⟩
  by_contra hji
  obtain ⟨k,_,hk'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset α).card < univ.card by simp [(Ne.symm hji)];omega)
  simp at hk'
  obtain ⟨hki,hkj⟩ := hk'
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
    (show ({k,i,j} : Finset α).card < univ.card by simp [hki,hkj,(Ne.symm hji)];omega)
  simp at hl
  obtain ⟨r,hr,hx⟩ := hs l
  exact hp.noTriangle h hu (Ne.symm hji) (Ne.symm hki) (Ne.symm hkj) (hi _ (Ne.symm hji)) (hi _ (Ne.symm hki))
    (hj _ (Ne.symm hkj)) r (by simp [hr,(Ne.symm hl.2.1)]) (by simp [hr,(Ne.symm hl.2.2)])
    (by simp [hr,(Ne.symm hl.1)]) hx

/-- Second alternative of 7.D. Any three distinct hubs give a triangle with
a disjoint edge, using any two vertices outside those hubs. -/
theorem starsLarge (h : MassRows D F γ) (hu : Joint D u) (hp : PairTrace F u v o G)
    (hk : 5 ≤ Fintype.card α) (hs : NoIsolate G) :
    (∃ i, Star G i) ∨ ∃ i j, DoubleStar G i j := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  obtain ⟨b,hab,he⟩ := hs a
  have ex : ∃ i, Hub G i := by
    rcases hp.hubOfEdge h hu (.inr hs) hab he with ha | hb
    · exact ⟨_,ha⟩
    · exact ⟨_,hb⟩
  obtain ⟨i,hi⟩ := ex
  by_cases hn : ∀ j, Hub G j → j = i
  · exact Or.inl ⟨i,hp.starOfUnique h hu (.inr hs) hi hn⟩
  push Not at hn
  obtain ⟨j,hj,hji⟩ := hn
  have only (k : α) (hk' : Hub G k) : k = i ∨ k = j := by
    by_contra! hn
    obtain ⟨hki,hkj⟩ := hn
    obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
      (show ({k,i,j} : Finset α).card < univ.card by simp [hki,hkj,(Ne.symm hji)];omega)
    simp at hl
    obtain ⟨m,_,hm⟩ := exists_mem_notMem_of_card_lt_card
      (show ({l,k,i,j} : Finset α).card < univ.card by
        simp [hl.1,hl.2.1,hl.2.2,hki,hkj,(Ne.symm hji)]; omega)
    simp at hm
    obtain ⟨r,hr,hx⟩ := hp.pair k m (Ne.symm hm.2.1)
    exact hp.noTriangle h hu (Ne.symm hji) (Ne.symm hl.2.1) (Ne.symm hl.2.2) (hi _ (Ne.symm hji)) (hi _ (Ne.symm hl.2.1))
      (hj _ (Ne.symm hl.2.2)) r (by simp [hr,(Ne.symm hki),(Ne.symm hm.2.2.1)])
      (by simp [hr,(Ne.symm hkj),(Ne.symm hm.2.2.2)]) (by simp [hr,hl.1,(Ne.symm hm.1)])
      (by simp [hx,hk' _ (Ne.symm hm.2.1)])
  refine Or.inr ⟨i,j,(Ne.symm hji),fun s t hst ↦ ⟨fun e ↦ ?_,?_⟩⟩
  · rcases hp.hubOfEdge h hu (.inr hs) hst e with h | h
    · exact (only _ h).imp Or.inl Or.inl
    · exact (only _ h).imp Or.inr Or.inr
  rintro ((rfl|rfl)|(rfl|rfl))
  · exact hi _ hst
  · exact hp.symm (hi _ hst.symm)
  · exact hj _ hst
  · exact hp.symm (hj _ hst.symm)

end PairTrace

end GroupOptimization.TrimodularIP.Caps
