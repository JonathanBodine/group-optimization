import TrimodularIP.Caps.Graph

/-! # Witness choice independence for a star or a double star -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {α : Type} {o : τ} {v : α → τ} {p : α → ι} {i j k l : ι}
  {a b e f : α} {r s : κ} {G : α → α → Prop}

variable {i' j' : α}

variable [Fintype α]

theorem otherPair (hc : 4 ≤ Fintype.card α) (a b : α) :
    ∃ c d : α, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by
  have hab : ({a,b} : Finset α).card ≤ 2 := by
    have := card_insert_le a {b};simp only [card_singleton] at this;omega
  obtain ⟨c,_,hc'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset α).card < univ.card by rw [card_univ];omega)
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
    (show ({c,a,b} : Finset α).card < univ.card by
      have := card_insert_le c {a,b};rw [card_univ];omega)
  simp only [mem_insert,mem_singleton,not_or] at hc' hd
  exact ⟨c,d,hc'.1,hc'.2,hd.2.1,hd.2.2,Ne.symm hd.1⟩

theorem DoubleStar.omitNoIsolate (hd : DoubleStar G i' j') (hc : 4 ≤ Fintype.card α)
    (a b : α) : NoIsolate (omitPair G a b) := by
  intro z
  by_cases hz : z = i' ∨ z = j'
  · obtain ⟨c,d,hca,hcb,hda,hdb,hcd⟩ := otherPair hc a b
    have aux (t) (hta : t ≠ a) (htb : t ≠ b) (hzt : z ≠ t) :
        omitPair G a b z t := ⟨(hd.2 z t hzt).mpr (by tauto),by tauto⟩
    by_cases hzc : z = c
    · subst z;exact ⟨d,hcd,aux d hda hdb hcd⟩
    exact ⟨c,hzc,aux c hca hcb hzc⟩
  push Not at hz
  by_cases he : z = a ∧ i' = b ∨ z = b ∧ i' = a
  · refine ⟨j',hz.2,(hd.2 z j' hz.2).mpr (by simp),?_⟩
    have := hd.1
    grind
  exact ⟨i',hz.1,(hd.2 z i' hz.1).mpr (by simp),he⟩


omit [Fintype α] in
theorem edgeObstruction (h : MassRows D F γ) (hu : Joint D u)
    (hp : PairTrace F u v o (omitPair G a b))
    (hs : SpokeTrace F u v o ∨ NoIsolate (omitPair G a b))
    (hab : a ≠ b) (ha : Hub G a)
    (he : e ≠ a) (he' : e ≠ b) (hn : ¬ G b e) : False := by
  refine hp.noSingle h hu hs hab.symm he'.symm he.symm ⟨ha _ he.symm,?_⟩
    (fun h ↦ h.2 (.inr ⟨rfl,rfl⟩)) (fun h ↦ hn h.1)
  tauto

theorem starObstruction (h : MassRows D F γ) (hu : Joint D u)
    (hp : PairTrace F u v o (omitPair G a b)) (hs : SpokeTrace F u v o)
    (hc : 4 ≤ Fintype.card α) (hab : a ≠ b) (ha : Star G a) : False := by
  obtain ⟨e,_,he,he',_⟩ := otherPair hc a b
  exact edgeObstruction h hu hp (.inl hs) hab (fun i hi ↦ (ha _ _ hi).mpr (.inl rfl)) he he'
    (fun hz ↦ ((ha b e he'.symm).mp hz).elim hab.symm he)

omit [Fintype α] in
theorem DoubleStar.flip (hd : DoubleStar G a b) : DoubleStar G b a :=
  ⟨hd.1.symm,fun _ _ hij ↦ (hd.2 _ _ hij).trans or_comm⟩

theorem doubleObstruction (h : MassRows D F γ) (hu : Joint D u)
    (hp : PairTrace F u v o (omitPair G a b))
    (hc : 4 ≤ Fintype.card α) (hab : a ≠ b) (ha : DoubleStar G a i') : False := by
  obtain ⟨e,f,hea,heb,hfa,hfb,hef⟩ := otherPair hc a b
  by_cases hb : b = i'
  · subst i'
    refine hp.noTwoParts h hu hab hea.symm hfa.symm heb.symm hfb.symm hef
      (fun h ↦ h.2 (.inl ⟨rfl,rfl⟩))
      ⟨(ha.2 _ _ hea.symm).mpr (by simp),by tauto⟩
      ⟨(ha.2 _ _ hfa.symm).mpr (by simp),by tauto⟩
      ⟨(ha.2 _ _ heb.symm).mpr (by simp),by tauto⟩ ?_
    intro h
    have := (ha.2 _ _ hef).mp h.1
    tauto
  have hub : Hub G a := fun i hi ↦ (ha.2 _ _ hi).mpr (by simp)
  have aux (z) (hza : z ≠ a) (hzb : z ≠ b) (hz : z ≠ i') : False := by
    apply edgeObstruction h hu hp (.inr (ha.omitNoIsolate hc _ _)) hab hub hza hzb
    intro hz'
    have := (ha.2 _ _ hzb.symm).mp hz'
    have := hab.symm
    tauto
  by_cases he : e = i'
  · subst i';exact aux f hfa hfb hef.symm
  exact aux e hea heb he

theorem ExactTrace.starForced (E : ExactTrace D F I p u v o) (h : LocalData D F γ I)
    (hu : Joint D u) (hs : SpokeTrace F u v o) (hc : 4 ≤ Fintype.card α)
    (hg : Star (graph D F I p (u o)) e) (hab : a ≠ b)
    (hedge : graph D F I p (u o) a b) (hr : PairRow D F I (p a) (p b) r) :
    centered F r (u o) = 2/3 := by
  by_contra hn
  rcases (hg _ _ hab).mp hedge with rfl|rfl
  · exact starObstruction h.rows hu (E.omit h hr hn) hs hc hab hg
  exact starObstruction h.rows hu (E.omit h hr.flip hn) hs hc hab.symm hg

theorem ExactTrace.doubleForced (E : ExactTrace D F I p u v o) (h : LocalData D F γ I)
    (hu : Joint D u) (hc : 4 ≤ Fintype.card α)
    (hg : DoubleStar (graph D F I p (u o)) e f) (hab : a ≠ b)
    (hedge : graph D F I p (u o) a b) (hr : PairRow D F I (p a) (p b) r) :
    centered F r (u o) = 2/3 := by
  by_contra hn
  rcases (hg.2 _ _ hab).mp hedge with (rfl|rfl)|(rfl|rfl)
  · exact doubleObstruction h.rows hu (E.omit h hr hn) hc hab hg
  · exact doubleObstruction h.rows hu (E.omit h hr.flip hn) hc hab.symm hg
  · exact doubleObstruction h.rows hu (E.omit h hr hn) hc hab hg.flip
  exact doubleObstruction h.rows hu (E.omit h hr.flip hn) hc hab.symm hg.flip

end GroupOptimization.TrimodularIP.Caps
