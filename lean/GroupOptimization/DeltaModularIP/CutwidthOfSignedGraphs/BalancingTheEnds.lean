import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

variable [DecidableEq V]

private theorem balancingTheEnds_aux_ends (H : SignedGraph V E) (b : ℕ)
    (hb : ∑ v, |imbalance H v| ≤ (b : ℤ)) :
    ∃ k : ℕ, k + k ≤ b ∧ ∃ (v : Fin (k+k) → V) (d d' : Fin (k+k) → ℤˣ),
      (∀ x, ∑ i, (if x = v i then (d i : ℤ) else 0) = -imbalance H x) ∧
      ∑ i, (d' i : ℤ) = 0 := by
  have even : Even (∑ v, imbalance H v) := by
    simp only [imbalance, SignedGraph.incidence, Matrix.of_apply]
    rw [sum_comm]
    apply even_sum
    intro e _
    simp only [sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true]
    rcases Int.units_eq_one_or (H.ε e) with h|h <;>
      rcases Int.units_eq_one_or (H.ε' e) with h'|h' <;> norm_num [h, h', Int.even_iff]
  let I := Σ v, Fin (imbalance H v).natAbs
  have card : (Fintype.card I : ℤ) = ∑ v, |imbalance H v| := by
    simp [I, Fintype.card_sigma]
  have aux : Even (∑ v, (|imbalance H v| - imbalance H v)) := by
    apply even_sum
    intro v _
    rw [Int.even_iff, Int.abs_eq_natAbs]
    omega
  rw [sum_sub_distrib] at aux
  obtain ⟨k, hk⟩ : Even (Fintype.card I) := by
    rw [Nat.even_iff]
    rw [Int.even_iff] at aux even
    omega
  let f := (Fintype.equivFinOfCardEq hk).symm
  let g := (finSumFinEquiv (m := k) (n := k)).symm
  let d (v : V) : ℤˣ := if imbalance H v < 0 then 1 else -1
  let u : Fin k ⊕ Fin k → ℤˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  refine ⟨k, by omega, fun i ↦ (f i).1, fun i ↦ d (f i).1, u ∘ g, ?_, ?_⟩
  · intro x
    rw [f.sum_comp (fun i : I ↦ if x = i.1 then (d i.1 : ℤ) else 0), Fintype.sum_sigma]
    by_cases h : imbalance H x < 0
    · simp [d,h,abs_of_neg h]
    simp [d,h,abs_of_nonneg (le_of_not_gt h)]
  · rw [show (∑ i, ((u ∘ g) i : ℤ)) = ∑ i, (u i : ℤ) from
      g.sum_comp (fun i ↦ (u i : ℤ)), Fintype.sum_sum_type]
    simp [u]

private theorem balancingTheEnds_aux_avoid {m k n : ℕ} (h : k + n < m)
    (p : Fin m → Fin n → Prop)
    (hd : ∀ i j e, p i e → p j e → i = j) :
    ∃ f : Fin (k+1) ↪ Fin m, ∀ i e, ¬ p (f i) e := by
  classical
  let s := univ.filter fun i ↦ ∃ e, p i e
  have hs : s.card ≤ n := by
    choose e he using fun i : s ↦ (mem_filter.mp i.property).2
    simpa using Fintype.card_le_of_injective e (by
      intro i j eq
      exact Subtype.ext (hd _ _ _ (he i) (eq.symm ▸ he j)))
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (k+1)) (β := ↥(sᶜ))
    (by simp; omega)
  refine ⟨f.trans (Function.Embedding.subtype _), fun i e hi ↦ ?_⟩
  exact mem_compl.mp (f i).property (mem_filter.mpr ⟨mem_univ _, e, hi⟩)

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem balancingTheEnds_aux_cycle {r s : ℕ} {H : SignedGraph V E}
    {G : SignedGraph (V ⊕ Fin r) (E ⊕ Fin s)} (ext : Extends H G)
    (Z : G.Cycle) (hz : Z.Unbalanced) (old : ∀ i, ∃ e, Z.edge i = .inl e) :
    ∃ Y : H.Cycle, Y.Unbalanced ∧ ∀ x ∈ Set.range Y.vertex,
      Sum.inl x ∈ Set.range Z.vertex := by
  choose e he using old
  have join (i) := Z.follows i
  simp only [SignedGraph.Joins, he, fun e ↦ (ext e).1, fun e ↦ (ext e).2.1] at join
  have hv (i) : ∃ v, Z.vertex i = Sum.inl v := by
    rcases join i with h|h
    · exact ⟨_, h.1.symm⟩
    exact ⟨_, h.2.symm⟩
  choose v hv using hv
  let Y : H.Cycle := {
    length := Z.length
    positive := Z.positive
    vertex := ⟨v, fun i j hij ↦ Z.vertex.injective (by rw [hv,hv,hij])⟩
    edge := ⟨e, fun i j hij ↦ Z.edge.injective (by rw [he,he,hij])⟩
    follows := by
      intro i
      change H.Joins (e i) (v i) (v (SignedGraph.next i))
      simpa only [hv, Sum.inl.injEq, SignedGraph.Joins] using join i }
  refine ⟨Y, ?_, ?_⟩
  · change (∏ i, H.σ (e i)) = -1
    simpa only [SignedGraph.Cycle.Unbalanced, SignedGraph.σ, he,
      fun e ↦ (ext e).2.2.1, fun e ↦ (ext e).2.2.2] using hz
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,hv i⟩

/-- Lemma L.1 (Balancing the ends). Add at most b vertices and b edges to obtain
loopless H⁺ with zero imbalance at every vertex and packing bounds a⁺ and q⁺.
Restricting any order along the inclusion of the old vertices cannot increase width. -/
theorem balancingTheEnds (H : SignedGraph V E) (a q b : ℕ) (hH : Loopless H)
    (ha : WordPackingAtMost H a) (hq : H.PackingAtMost q)
    (hb : ∑ v, |imbalance H v| ≤ (b : ℤ)) :
    ∃ r s : ℕ, r ≤ b ∧ s ≤ b ∧
      ∃ H' : SignedGraph (V ⊕ Fin r) (E ⊕ Fin s), Extends H H' ∧ BalancedEnds H' a q b ∧
        ∀ π : (V ⊕ Fin r) ↪ ℕ, width H (Function.Embedding.inl.trans π) ≤ width H' π := by
  classical
  obtain ⟨k, hk, v, d, d', hd, hd'⟩ := balancingTheEnds_aux_ends H b hb
  -- The new ends come in opposite pairs, so they can all share one new vertex.
  let r := min b 1
  let z (i : Fin (k+k)) : Fin r := ⟨0, by have := i.isLt; unfold r; omega⟩
  let G : SignedGraph (V ⊕ Fin r) (E ⊕ Fin (k+k)) :=
    ⟨Sum.elim (Sum.inl ∘ H.left) (Sum.inl ∘ v), Sum.elim (Sum.inl ∘ H.right) (Sum.inr ∘ z),
      Sum.elim H.ε d, Sum.elim H.ε' d'⟩
  have ext : Extends H G := fun _ ↦ ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨r, k+k, min_le_left .., hk, G, ext, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (e|e)
    · exact fun he ↦ hH e (Sum.inl.inj he)
    simp [G]
  · rintro (x|x) <;> rw [imbalance, Fintype.sum_sum_type]
    · simp only [SignedGraph.incidence, Matrix.of_apply, G, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
      rw [hd]
      exact add_neg_cancel (imbalance H x)
    have h (i) : x = z i := by unfold r at x; omega
    simpa [SignedGraph.incidence, G, fun i ↦ (h i).symm] using hd'
  · rintro ⟨W, hw, dis⟩
    obtain ⟨f,hf⟩ := balancingTheEnds_aux_avoid
      (show a + (k+k) < aPlus a b + 1 by unfold aPlus; omega)
      (fun i e ↦ Sum.inr e ∈ W i)
      (fun i j e hi hj ↦ Classical.byContradiction fun h ↦ disjoint_left.mp (dis h) hi hj)
    let U (i) := univ.filter fun e ↦ Sum.inl e ∈ W (f i)
    have old (i) : ∀ x ∈ W (f i), ∃ e ∈ U i, Sum.inl e = x := by
      rintro (e|e) he
      · exact ⟨e,mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
      exact (hf i e he).elim
    apply ha
    refine ⟨U, fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨x,hx⟩ := (hw (f i)).1
      obtain ⟨e,he,_⟩ := old i x hx
      exact ⟨e,he⟩
    · intro x
      rw [← (hw (f i)).2 (.inl x)]
      exact sum_bij (fun e _ ↦ .inl e) (fun _ he ↦ (mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Sum.inl.inj h) (by simpa only [exists_prop] using old i)
        (by intros; simp [G, SignedGraph.incidence])
    · intro i j hij
      exact disjoint_left.mpr fun _ hi hj ↦ disjoint_left.mp (dis (f.injective.ne hij))
        (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · rintro ⟨Z,hz,dis⟩
    obtain ⟨f,hf⟩ := balancingTheEnds_aux_avoid
      (show q + r < qPlus q b + 1 by unfold qPlus r; omega)
      (fun i x ↦ Sum.inr x ∈ Set.range (Z i).vertex)
      (fun i j x hi hj ↦ Classical.byContradiction fun h ↦ Set.disjoint_left.mp (dis h) hi hj)
    have old (i) (t) : ∃ e, (Z (f i)).edge t = Sum.inl e := by
      cases he : (Z (f i)).edge t with
      | inl e => exact ⟨_,rfl⟩
      | inr e =>
        have hh := (Z (f i)).follows t
        rw [he] at hh
        rcases hh with h|h
        · exact (hf i (z e) ⟨_,h.2.symm⟩).elim
        exact (hf i (z e) ⟨_,h.2.symm⟩).elim
    choose Y hy sub using fun i ↦ balancingTheEnds_aux_cycle ext _ (hz (f i)) (old i)
    exact hq ⟨Y,hy,fun i j hij ↦ Set.disjoint_left.mpr fun x hi hj ↦
      Set.disjoint_left.mp (dis (f.injective.ne hij)) (sub i x hi) (sub j x hj)⟩
  · intro π
    apply Finset.sup_le
    intro x _
    apply le_trans _ (Finset.le_sup (f := fun y ↦
      (univ.filter fun e ↦ ¬ (π (G.left e) ≤ π y ↔ π (G.right e) ≤ π y)).card)
      (mem_univ (Sum.inl x)))
    exact card_le_card_of_injOn Sum.inl
      (fun _ he ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ Sum.inl.inj h)

end GroupOptimization.DeltaModularIP
end
