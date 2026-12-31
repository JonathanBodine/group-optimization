import GeneralDeltaIP.FlowEqualityGeometry.Track

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

/-- One level transition permits one token to move through an empty interval.
A transition may also keep all occupied columns. -/
inductive Jump : Finset (Fin w) → Finset (Fin w) → Prop
  | stay (S) : Jump S S
  | cross (S : Finset (Fin w)) (j k : Fin w)
      (clear : ∀ i ∈ S, i.val < min j.val k.val ∨ max j.val k.val < i.val) :
      Jump (insert j S) (insert k S)

inductive Plan : ℕ → Finset (Fin w) → Finset (Fin w) → Prop
  | empty (S) : Plan 0 S S
  | single {S T : Finset (Fin w)} (step : Jump S T) : Plan 1 S T
  | seq {i j : ℕ} {S T U : Finset (Fin w)} (p : Plan i S T) (q : Plan j T U) :
      Plan (i+j) S U

namespace Plan

theorem rev {S T : Finset (Fin w)} (p : Plan n S T) : Plan n T S := by
  induction p with
  | empty => exact .empty _
  | single p =>
    apply single
    cases p with
    | stay => exact .stay _
    | cross S j k h => exact .cross _ _ _ (by simpa only [min_comm k.val,max_comm k.val] using h)
  | seq _ _ a b => rw [add_comm]; exact b.seq a

def first (w n : ℕ) := univ.filter fun j : Fin w ↦ j.val < n

@[simp] theorem in_first {i : Fin w} : i ∈ first w n ↔ i.val < n := by simp [first]

theorem size (h : n ≤ w) : (first w n).card = n := by
  rcases h.eq_or_lt with rfl|h
  · rw [show first n n = univ by ext; simp,card_univ,Fintype.card_fin]
  let j : Fin w := ⟨n,h⟩
  have eq : first w n = Iio j := by ext; simp [Fin.lt_def,j]
  rw [eq,Fin.card_Iio]

private theorem packTo (S : Finset (Fin w)) (n : ℕ) (bound : n ≤ w) :
    ∃ T, Plan n S T ∧ T.card = S.card ∧ first w (min n S.card) ⊆ T := by
  induction n with
  | zero => exact ⟨S,empty _,rfl,by simp [first]⟩
  | succ n ih =>
    obtain ⟨T,p,eq,sub⟩ := ih (by omega)
    by_cases done : S.card ≤ n
    · exact ⟨T,p.seq (.single (.stay T)),eq,by
        rwa [min_eq_right (by omega : S.card ≤ n+1),← min_eq_right done]⟩
    rw [min_eq_left (by omega : n ≤ S.card)] at sub
    rw [min_eq_left (by omega : n+1 ≤ S.card)]
    let j : Fin w := ⟨n,by omega⟩
    have need : first w (n+1) ⊆ insert j (first w n) := by
      intro i hi
      have := in_first.mp hi
      apply mem_insert.mpr
      by_cases h : i.val = n
      · exact .inl (Fin.ext h)
      exact .inr (in_first.mpr (by omega))
    by_cases hj : j ∈ T
    · exact ⟨_,p.seq (.single (.stay T)),eq,need.trans (insert_subset hj sub)⟩
    have ne : (T \ first w n).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset sub,size (by omega : n ≤ w)]
      omega
    let k := (T \ first w n).min' ne
    have hk : k ∈ T ∧ k ∉ first w n := mem_sdiff.mp (min'_mem _ ne)
    have kn : n ≤ k.val := le_of_not_gt (fun h ↦ hk.2 (in_first.mpr h))
    have clear : ∀ i ∈ T.erase k, i.val < min k.val j.val ∨ max k.val j.val < i.val := by
      intro i hi
      obtain ⟨ne',mem⟩ := mem_erase.mp hi
      have jj : j.val = n := rfl
      by_cases h : i.val < n
      · left;omega
      have le : k ≤ i := min'_le _ _ (mem_sdiff.mpr ⟨mem,fun h' ↦ h (in_first.mp h')⟩)
      have lt : k.val < i.val := show k < i from lt_of_le_of_ne le (Ne.symm ne')
      right;omega
    have move := Jump.cross _ _ _ clear
    rw [insert_erase hk.1] at move
    refine ⟨_,p.seq (.single move),?_,need.trans (insert_subset_insert _ ?_)⟩
    · rw [card_insert_of_notMem (fun h ↦ hj (mem_of_mem_erase h)),
        card_erase_add_one hk.1,eq]
    exact fun _ hi ↦ mem_erase.mpr ⟨fun e ↦ hk.2 (e ▸ hi),sub hi⟩

theorem sorted (S : Finset (Fin w)) : Plan w S (first w S.card) := by
  obtain ⟨T,p,eq,sub⟩ := packTo S w le_rfl
  have le : S.card ≤ w := by simpa using card_le_univ S
  rw [min_eq_right le] at sub
  rwa [eq_of_subset_of_card_le sub (by rw [eq,size le])]

theorem link {S T : Finset (Fin w)} (h : S.card = T.card) : Plan (w+w) S T := by
  have p := sorted S
  rw [h] at p
  exact p.seq (sorted T).rev

end Plan

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
