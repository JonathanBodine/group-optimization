import GeneralDeltaChallenges.FlowScalarArray

/-! # Recovering a value by removing a 0101 subsequence -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m a b c d : ℕ} {X S : Finset ℕ}

theorem rect_slots (hr : b ≤ p) (ha : a ≤ m) : Slots p m (rect p b a) := by
  constructor
  · intro i h
    simp [rect] at h
    rw [mem_range]
    omega
  have dis : Disjoint (range (p-b)) (Ico (p-b+a) (p+a)) :=
    disjoint_left.mpr fun i h g ↦ by simp at h g; omega
  rw [rect,card_union_of_disjoint dis,card_range,Nat.card_Ico]
  omega

theorem pair_slots (h : X ⊆ range (p+m)) (size : X.card + 2 = p) (lt : a < b)
    (endp : b < p+m) (na : a ∉ X) (nb : b ∉ X) : Slots p m (addPair X a b) := by
  refine ⟨insert_subset (mem_range.mpr (lt.trans endp)) (insert_subset (mem_range.mpr endp) h),?_⟩
  rw [addPair,card_insert_of_notMem (by simp [lt.ne,na]),card_insert_of_notMem nb]
  exact size

theorem Quad.ac (h : Quad p m X a b c d) : Slots p m (addPair X a c) :=
  pair_slots h.inside h.count (h.ab.trans h.bc) (h.cd.trans h.stop) h.na h.nc

theorem Quad.bd (h : Quad p m X a b c d) : Slots p m (addPair X b d) :=
  pair_slots h.inside h.count (h.bc.trans h.cd) h.stop h.nb h.nd

theorem Quad.left (h : Quad p m X a b c d) : Slots p m (addPair X a b) :=
  pair_slots h.inside h.count h.ab (h.bc.trans (h.cd.trans h.stop)) h.na h.nb

theorem Quad.right (h : Quad p m X a b c d) : Slots p m (addPair X c d) :=
  pair_slots h.inside h.count h.cd h.stop h.nc h.nd

theorem Quad.ad (h : Quad p m X a b c d) : Slots p m (addPair X a d) :=
  pair_slots h.inside h.count (h.ab.trans (h.bc.trans h.cd)) h.stop h.na h.nd

theorem Quad.mid (h : Quad p m X a b c d) : Slots p m (addPair X b c) :=
  pair_slots h.inside h.count h.bc (h.cd.trans h.stop) h.nb h.nc

variable {V W : Finset ℕ → ℤ} (hv : Plucker p m V) (hw : Plucker p m W)
  (eq : ∀ r ≤ p, ∀ a ≤ m, V (rect p r a) = W (rect p r a))

include hv hw eq in
private theorem scan (a b d : ℕ) (S : Finset ℕ) (slots : Slots p m S)
    (ab : a ≤ b) (stop : d ≤ p+m)
    (before : ∀ i < a, i ∈ S) (gap : ∀ i, a ≤ i → i < b → i ∉ S)
    (after : ∀ i ∈ S, i < d) : V S = W S := by
  by_cases reach : d ≤ b
  · have same : S = range a := by
      ext i
      rw [mem_range]
      exact ⟨fun h ↦ by have := after i h; exact lt_of_not_ge fun hi ↦ gap i hi (by omega) h,
        before i⟩
    have e := slots.2
    rw [same,card_range] at e
    simpa [rect,same,e] using eq 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  by_cases hb : b ∈ S
  · by_cases h : a = b
    · exact scan (a+1) (a+1) d S slots le_rfl stop
        (fun i hi ↦ if e : i = b then e.symm ▸ hb else before i (by omega))
        (fun _ h g ↦ False.elim (by omega)) after
    by_cases hd : d-1 ∈ S
    · by_cases cover : ∀ i, b ≤ i → i < d → i ∈ S
      · have same : S = range a ∪ Ico b d := by
          ext i
          rw [mem_union,mem_range,mem_Ico]
          constructor
          · intro hi
            have := after i hi
            by_cases small : i < a
            · exact Or.inl small
            exact Or.inr ⟨le_of_not_gt fun g ↦ gap i (by omega) g hi,this⟩
          exact fun g ↦ g.elim (before i) (fun h ↦ cover _ h.1 h.2)
        have e := slots.2
        have dis : Disjoint (range a) (Ico b d) :=
          disjoint_left.mpr fun i u v ↦ by simp at u v; omega
        rw [same,card_union_of_disjoint dis,card_range,Nat.card_Ico] at e
        have r : S = rect p (p-a) (b-a) := by
          rw [same,rect,show p-(p-a) = a by omega,show a+(b-a) = b by omega,
            show p+(b-a) = d by omega]
        rw [r]
        exact eq _ (by omega) _ (by omega)
      push Not at cover
      obtain ⟨c,bc,cd,nc⟩ := cover
      have bc' : b < c := lt_of_le_of_ne bc fun e ↦ nc (e ▸ hb)
      have cd' : c < d-1 := by
        have ne : c ≠ d-1 := fun e ↦ nc (e.symm ▸ hd)
        omega
      let X := (S.erase b).erase (d-1)
      have q : Quad p m X a b c (d-1) := by
        refine ⟨(erase_subset _ _).trans ((erase_subset _ _).trans slots.1),?_,
          by omega,bc',cd',by omega,?_,?_,?_,?_⟩
        · have mem : d-1 ∈ S.erase b := mem_erase.mpr ⟨by omega,hd⟩
          have := slots.2
          unfold X
          rw [card_erase_of_mem mem,card_erase_of_mem hb]
          have := card_pos.mpr ⟨_,mem⟩
          rw [card_erase_of_mem hb] at this
          omega
        · simp [X,gap a le_rfl (by omega)]
        · simp [X]
        · simp [X,nc]
        simp [X]
      have prefixX (i) (hi : i < a) : i ∈ X :=
        mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,before i hi⟩⟩
      have endX (i) (hi : i ∈ X) : i < d-1 := by
        obtain ⟨ne,hi⟩ := mem_erase.mp hi
        have := after i (mem_erase.mp hi).2
        omega
      have initial (u) (hu : u < d) (valid : Slots p m (addPair X a u)) :
          V (addPair X a u) = W (addPair X a u) := by
        refine scan (a+1) (a+1) d _ valid le_rfl stop ?_ (fun _ h g ↦ False.elim (by omega)) ?_
        · intro i hi
          by_cases e : i = a
          · simp [addPair,e]
          exact mem_insert_of_mem (mem_insert_of_mem (prefixX i (by omega)))
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · omega
        · omega
        have := endX i hi
        omega
      have mid : V (addPair X b c) = W (addPair X b c) := by
        refine scan a b (d-1) _ q.mid ab (by omega)
          (fun i hi ↦ mem_insert_of_mem (mem_insert_of_mem (prefixX i hi))) ?_ ?_
        · intro i lo hi
          simp [addPair,X,gap i lo hi,show i ≠ b by omega,show i ≠ c by omega]
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi <;> [omega;omega;exact endX i hi]
      have right : V (addPair X c (d-1)) = W (addPair X c (d-1)) := by
        refine scan a (b+1) d _ q.right (by omega) stop
          (fun i hi ↦ mem_insert_of_mem (mem_insert_of_mem (prefixX i hi))) ?_ ?_
        · intro i lo hi
          by_cases e : i = b
          · simp [addPair,X,e,show b ≠ c by omega,show b ≠ d-1 by omega]
          simp [addPair,X,gap i lo (by omega),show i ≠ c by omega,show i ≠ d-1 by omega]
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · omega
        · omega
        have := endX i hi
        omega
      have same : addPair X b (d-1) = S := by
        unfold addPair X
        rw [insert_erase (mem_erase.mpr ⟨by omega,hd⟩),insert_erase hb]
      have val := hv q
      rw [initial c cd q.ac,initial b (by omega) q.left,initial _ (by omega) q.ad,
        right,mid,← hw q,same] at val
      exact add_left_cancel val
    exact scan a b (d-1) S slots ab (by omega) before gap fun i hi ↦ by
      have := after i hi
      have : i ≠ d-1 := fun e ↦ hd (e ▸ hi)
      omega
  exact scan a (b+1) d S slots (by omega) stop before
    (fun i lo hi ↦ if e : i = b then e.symm ▸ hb else gap i lo (by omega)) after
termination_by (p+m-a,d,p+m-b)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

theorem arrayUnique : ArrayUnique := by
  intro p m V W hv hw eq S h
  exact scan hv hw eq 0 0 (p+m) S h le_rfl le_rfl
    (fun _ h ↦ False.elim (by omega)) (fun _ _ h ↦ False.elim (by omega))
    (fun _ hi ↦ mem_range.mp (h.1 hi))

end GroupOptimization.GeneralDeltaIP.FlowScalar
