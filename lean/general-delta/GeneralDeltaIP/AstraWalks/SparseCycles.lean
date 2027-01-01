import GeneralDeltaChallenges.AstraWalksDependent

/-! # One independent vertex for every seven, including the last group -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable {S Z D : Finset (Place V I P)} {w u v : Place V I P}
  {ξ : ℕ} {e : Link f p} {A B : Finset (Place V I P)}

variable {J : Type}

theorem sparse_pick (F : J → Finset J) (small : ∀ i, (F i).card ≤ 3) (U : Finset J) :
    ∃ T ⊆ U, U.card ≤ 7*T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → j ∉ F i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases m : U.Nonempty
    · have few : ∃ i ∈ U, (U.filter fun j ↦ i ∈ F j).card ≤ 3 := by
        apply exists_le_of_sum_le m
        calc
          _ = ∑ i ∈ U, ∑ j ∈ U, if i ∈ F j then 1 else 0 := by simp
          _ = ∑ j ∈ U, ∑ i ∈ U, if i ∈ F j then 1 else 0 := sum_comm
          _ ≤ ∑ _j ∈ U, 3 := by
            apply sum_le_sum
            intro j _
            simp only [← sum_filter,sum_const,smul_eq_mul,mul_one]
            exact (card_le_card fun _ h ↦ (mem_filter.mp h).2).trans (small j)
      obtain ⟨i,a,b⟩ := few
      let incoming := U.filter fun j ↦ i ∈ F j
      let bad := insert i (F i ∪ incoming)
      have loss : bad.card ≤ 7 :=
        (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
          (Nat.add_le_add (small i) b)) _)
      have lt : U \ bad ⊂ U :=
        ⟨sdiff_subset,fun h ↦ (mem_sdiff.mp (h a)).2 (mem_insert_self ..)⟩
      obtain ⟨T,sub,size,good⟩ := ih _ lt
      have avoid (j) (hj : j ∈ T) : j ≠ i ∧ j ∉ F i ∧ i ∉ F j := by
        obtain ⟨mem,out⟩ := mem_sdiff.mp (sub hj)
        simpa [bad,incoming,mem] using out
      refine ⟨insert i T,insert_subset a (sub.trans sdiff_subset),?_,?_⟩
      · rw [card_insert_of_notMem (fun h ↦ (avoid i h).1 rfl)]
        have := card_sdiff_add_card_inter U bad
        have := card_le_card (inter_subset_right (s₁ := U) (s₂ := bad))
        omega
      intro x hx y hy ne
      rcases mem_insert.mp hx with eq|hx
      · subst x
        exact (avoid _ ((mem_insert.mp hy).resolve_left ne.symm)).2.1
      rcases mem_insert.mp hy with eq|hy
      · subst y
        exact (avoid _ hx).2.2
      exact good _ hx _ hy ne
    exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp m],by simp⟩

theorem sparse_cycles [Fintype J] (h : FewCycles f q) (F : J → Finset J)
    (small : ∀ i, (F i).card ≤ 3) (R : J → Finset I) (neg : ∀ i, Trails.Negative f (R i))
    (dis : ∀ i j, i ≠ j → i ∉ F j → j ∉ F i → Disjoint (vertices f (R i)) (vertices f (R j))) :
    Fintype.card J ≤ 7*q := by
  obtain ⟨T,_,s,u⟩ := sparse_pick F small univ
  have d := h (fun i : T ↦ R i.val) (fun i ↦ neg i.val)
    (fun i j ne ↦ dis _ _ (fun e ↦ ne (Subtype.ext e))
      (u _ j.property _ i.property (fun e ↦ ne (Subtype.ext e.symm)))
      (u _ i.property _ j.property (fun e ↦ ne (Subtype.ext e))))
  rw [Fintype.card_coe] at d
  simpa using s.trans (Nat.mul_le_mul_left 7 d)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports