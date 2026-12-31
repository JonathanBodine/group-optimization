import GeneralDeltaChallenges.GridPaths

/-! # Shortest paths in the adjacency graph of the row types -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset
open scoped Classical

namespace Paths

variable {T : Type} {F : Set (Set T)} {v x y : T} {i j : ℕ} {D : Set T}

/-- Reachability in at most the given number of steps. -/
def ball (F : Set (Set T)) (v : T) : ℕ → Set T
  | 0 => {v}
  | i+1 => {x | ∃ y ∈ ball F v i, x ∈ insert y (adjacentTypes F y)}

theorem grow (h : x ∈ ball F v i) : x ∈ ball F v (i+1) :=
  ⟨x,h,Set.mem_insert _ _⟩

theorem mono (le : i ≤ j) : ball F v i ⊆ ball F v j := by
  induction j, le using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact fun _ h ↦ grow (ih h)

theorem step (h : x ∈ ball F v i) (d : D ∈ F) (xd : x ∈ D) (yd : y ∈ D) :
    y ∈ ball F v (i+1) := by
  by_cases same : y = x
  · exact same.symm ▸ grow h
  exact ⟨x,h,.inr ⟨same,D,d,xd,yd⟩⟩

theorem inside (start : v ∈ ⋃₀ F) (i : ℕ) : ball F v i ⊆ ⋃₀ F := by
  induction i with
  | zero => exact Set.singleton_subset_iff.mpr start
  | succ i ih =>
    rintro x ⟨y,hy,(rfl|⟨_,D,d,_,xd⟩)⟩
    · exact ih hy
    exact ⟨D,d,xd⟩

theorem bound [Fintype T] {k : ℕ} (degree : ∀ v, (adjacentTypes F v).ncard ≤ k)
    (v : T) (i : ℕ) : (ball F v i).ncard ≤ (k+1)^i := by
  induction i with
  | zero => simp [ball]
  | succ i ih =>
    let near := fun x ↦ (insert x (adjacentTypes F x)).toFinset
    have count (x) (_ : x ∈ (ball F v i).toFinset) : (near x).card ≤ k+1 := by
      unfold near
      rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (degree x) _)
    have cover : (ball F v (i+1)).toFinset ⊆ (ball F v i).toFinset.biUnion near := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := Set.mem_toFinset.mp hx
      exact mem_biUnion.mpr ⟨y,Set.mem_toFinset.mpr hy,Set.mem_toFinset.mpr hxy⟩
    have h := (card_le_card cover).trans (card_biUnion_le_card_mul _ near _ count)
    simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
    rw [pow_succ]
    exact h.trans (Nat.mul_le_mul_right _ ih)

structure AtDistance (F : Set (Set T)) (v : T) (i : ℕ) (x : T) : Prop where
  reached : x ∈ ball F v i
  new : ∀ j < i, x ∉ ball F v j

theorem AtDistance.near (a : AtDistance F v i x) (b : AtDistance F v j y)
    (d : D ∈ F) (xd : x ∈ D) (yd : y ∈ D) : j ≤ i+1 :=
  le_of_not_gt fun gt ↦ b.new _ gt (step a.reached d xd yd)

theorem AtDistance.previous (h : AtDistance F v (i+1) x) :
    ∃ y, AtDistance F v i y ∧ ∃ D ∈ F, y ∈ D ∧ x ∈ D := by
  obtain ⟨y,hy,edge⟩ := h.reached
  rcases edge with rfl|⟨_,D,d,yd,xd⟩
  · exact (h.new _ (Nat.lt_succ_self _) hy).elim
  exact ⟨y,⟨hy,fun j lt mem ↦ h.new _ (Nat.succ_lt_succ lt) (step mem d yd xd)⟩,
    D,d,yd,xd⟩

/-- Follow predecessors, storing the vertex at each distance. -/
theorem AtDistance.trace (h : AtDistance F v i x) :
    ∃ p : ℕ → T, p i = x ∧ (∀ j ≤ i, AtDistance F v j (p j)) ∧
      ∀ j < i, ∃ D ∈ F, p j ∈ D ∧ p (j+1) ∈ D := by
  induction i generalizing x with
  | zero =>
    refine ⟨fun _ ↦ x,rfl,?_,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
    intro j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ i ih =>
    obtain ⟨y,prev,D,d,yd,xd⟩ := h.previous
    obtain ⟨p,last,dist,edges⟩ := ih prev
    let q := fun j ↦ if j ≤ i then p j else x
    have same (j : ℕ) (le : j ≤ i) : q j = p j := ite_eq_left le
    have endpt : q (i+1) = x := ite_eq_right (by omega)
    refine ⟨q,endpt,?_,?_⟩
    · intro j hj
      rcases lt_or_eq_of_le hj with lt|rfl
      · rw [same j (by omega)]
        exact dist _ (by omega)
      rwa [endpt]
    intro j hj
    rw [same j (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [same (j+1) lt]
      exact edges j lt
    rw [endpt,last]
    exact ⟨D,d,yd,xd⟩

/-- All vertices of an edge have distances differing by at most one. Thus
the edge witnessing a step cannot contain a third vertex of the path. -/
theorem AtDistance.path (h : AtDistance F v i x) (start : v ∈ ⋃₀ F) :
    ∃ p, PathEdges F i p := by
  obtain ⟨p,_,dist,edges⟩ := h.trace
  let q := fun j : Fin (i+1) ↦ p j.val
  have atD (j : Fin (i+1)) : AtDistance F v j.val (q j) := dist _ (Nat.le_of_lt_succ j.isLt)
  refine ⟨q,?_,fun j ↦ inside start _ (atD j).reached,?_⟩
  · intro a b eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact ((atD b).new _ lt (eq ▸ (atD a).reached)).elim
    · exact same
    exact ((atD a).new _ gt (eq.symm ▸ (atD b).reached)).elim
  intro a
  obtain ⟨D,d,left,right⟩ := edges a.val a.isLt
  change q a.castSucc ∈ D at left
  change q a.succ ∈ D at right
  refine ⟨D,d,fun j ↦ ⟨fun hit ↦ ?_,?_⟩⟩
  · have hi := (atD a.castSucc).near (atD j) d left hit
    have lo := (atD j).near (atD a.succ) d hit right
    change j.val ≤ a.val+1 at hi
    change a.val+1 ≤ j.val+1 at lo
    rw [Fin.ext_iff,Fin.ext_iff]
    change j.val = a.val ∨ j.val = a.val+1
    omega
  rintro (rfl|rfl)
  · exact left
  exact right

end Paths

theorem longPath : LongPath := by
  intro n k hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨(k+1)^i+1,by omega,?_⟩
  intro T _ F conn degree many
  obtain ⟨v,start⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < (⋃₀ F).ncard by omega)
  have proper : Paths.ball F v i ⊂ ⋃₀ F := by
    refine ⟨Paths.inside start i,fun le ↦ ?_⟩
    have := (Set.ncard_le_ncard le).trans (Paths.bound degree v i)
    omega
  have root : v ∈ Paths.ball F v i := Paths.mono (Nat.zero_le i)
    (show v ∈ Paths.ball F v 0 from rfl)
  obtain ⟨D,d,⟨x,xd,hx⟩,⟨y,yd,out⟩⟩ := conn _ proper ⟨v,root⟩
  have last : Paths.AtDistance F v (i+1) y :=
    ⟨Paths.step hx d xd yd,fun _ lt h ↦ out (Paths.mono (Nat.le_of_lt_succ lt) h)⟩
  exact last.path start

end GroupOptimization.GeneralDeltaIP.Grid
