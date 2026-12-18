import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Positions

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {A B I O H J : Finset V} {L M N : Region V E} {w l t : ℕ} {g : E → G} {K : AddSubgroup G}

variable {C : Chain D w l true} {a b c : ℕ}

theorem apartBlocks (h : C.Trimmed) (hc : c ≤ l) :
    Disjoint (block C a b).nodes (block C b c).nodes := by
  apply Set.disjoint_left.mpr
  intro v hv hv'
  rcases node.mp hv with ⟨i,hi,hi'⟩|⟨i,hi,P,hp,k,hk⟩ <;>
    rcases node.mp hv' with ⟨j,hj,hj'⟩|⟨j,hj,Q,hq,r,hr⟩
  · exact Set.disjoint_left.mp (C.apart (fun e ↦ by
      have := indexInj C (by omega : i < l) (by omega : j < l) e
      omega)) hi' hj'
  · rcases loc h (by omega) (by omega) hq hr hi' with h|h <;> omega
  · rcases loc h (by omega) (by omega) hp hk hj' with h|h <;> omega
  exact Set.disjoint_left.mp (C.separate _ _ _ _ (fun e ↦ by
    have := indexInj C (by omega : i < l) (by omega : j < l) e
    omega) hp hq) ⟨k,hk⟩ ⟨r,hr⟩

private theorem divide (ha : a < b) (hb : b < c) (p q : ℕ → Prop) (r : Prop)
    (eq : q (b-1) ↔ r) :
    ((∃ i, (a ≤ i ∧ i < c) ∧ p i) ∨ (∃ i, (a ≤ i ∧ i < c-1) ∧ q i)) ↔
    (((∃ i, (a ≤ i ∧ i < b) ∧ p i) ∨ (∃ i, (a ≤ i ∧ i < b-1) ∧ q i)) ∨ r) ∨
    ((∃ i, (b ≤ i ∧ i < c) ∧ p i) ∨ (∃ i, (b ≤ i ∧ i < c-1) ∧ q i)) := by
  constructor
  · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · by_cases e : i < b
      · exact .inl (.inl (.inl ⟨i,by omega,h⟩))
      exact .inr (.inl ⟨i,by omega,h⟩)
    · rcases lt_trichotomy i (b-1) with e|e|e
      · exact .inl (.inl (.inr ⟨i,by omega,h⟩))
      · exact .inl (.inr (eq.mp (e ▸ h)))
      exact .inr (.inr ⟨i,by omega,h⟩)
  rintro (((⟨i,hi,h⟩|⟨i,hi,h⟩)|h)|(⟨i,hi,h⟩|⟨i,hi,h⟩))
  · exact .inl ⟨i,by omega,h⟩
  · exact .inr ⟨i,by omega,h⟩
  · exact .inr ⟨b-1,by omega,eq.mpr h⟩
  · exact .inl ⟨i,by omega,h⟩
  exact .inr ⟨i,by omega,h⟩

theorem splitBlock (h : C.Trimmed) (ha : a < b) (hb : b < c) (hc : c ≤ l) :
    Nonempty (Gap D w (block C a b) (block C b c) (block C a c) (exitSet C b) (entry C b)) := by
  obtain ⟨P,hp⟩ := Option.isSome_iff_exists.mp ((C.existsJoin (idx C (b-1))).mpr (.inl rfl))
  obtain ⟨hs,ht⟩ := C.ends _ _ hp
  rw [← successor,show b-1+1 = b by omega] at ht
  have sep (j) (hj : j < l) (hne : b-1 ≠ j) (Q) (hq : C.join (idx C j) = some Q) :=
    C.separate _ _ _ _ (fun e ↦ hne (indexInj C (by omega) hj e)) hp hq
  refine ⟨P,hs,ht,apartBlocks h hc,?_,?_,?_,?_⟩
  · intro i v hv h'
    rcases node.mp h' with ⟨j,hj,hj'⟩|⟨j,hj,Q,hq,hv'⟩
    · rcases loc h (by omega) (by omega) hp hv hj' with e|e
      · exact e.2
      omega
    exact (Set.disjoint_left.mp (sep j (by omega) (by omega) Q hq) ⟨i,hv⟩ hv').elim
  · intro i v hv h'
    rcases node.mp h' with ⟨j,hj,hj'⟩|⟨j,hj,Q,hq,hv'⟩
    · rcases loc h (by omega) (by omega) hp hv hj' with e|e
      · omega
      exact e.2
    exact (Set.disjoint_left.mp (sep j (by omega) (by omega) Q hq) ⟨i,hv⟩ hv').elim
  · ext v
    simp only [Set.mem_union,node]
    apply divide ha hb
    simp [hp,track]
  ext e
  simp only [Set.mem_union,edge]
  apply divide ha hb
  simp [hp]

theorem intervalBand (h : C.Trimmed) (ha : a < b) (hb : b ≤ l) :
    Band D w (block C a b) (entry C a) (exitSet C b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have one : Band D w (block C b (b+1)) (entry C b) (exitSet C (b+1)) := by
      have eq : block C b (b+1) = (C.cluster (idx C b)).part := by
        have hn : (block C b (b+1)).nodes = (C.cluster (idx C b)).part.nodes := by
          ext v
          rw [node]
          constructor
          · rintro (⟨i,hi,hv⟩|⟨i,hi,_⟩)
            · exact (by omega : i = b) ▸ hv
            omega
          exact fun hv ↦ .inl ⟨b,by omega,hv⟩
        have he : (block C b (b+1)).edges = (C.cluster (idx C b)).part.edges := by
          ext v
          rw [edge]
          constructor
          · rintro (⟨i,hi,hv⟩|⟨i,hi,_⟩)
            · exact (by omega : i = b) ▸ hv
            omega
          exact fun hv ↦ .inl ⟨b,by omega,hv⟩
        exact congrArg₂ Region.mk hn he
      rw [eq]
      exact singleBand h _
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl|ha
    · exact one
    obtain ⟨u⟩ := splitBlock h ha (Nat.lt_succ_self b) hb
    exact u.band (ih ha (by omega)) one

end GroupOptimization.GroupConstrainedIP.Routing
