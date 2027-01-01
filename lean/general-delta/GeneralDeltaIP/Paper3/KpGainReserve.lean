import GeneralDeltaIP.Paper3.KpGainProbe

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


variable {σ : Bits (M ⊕ C)} {w : C → Bits M} {φ : Coord k}
    {R : C → M → ZMod 2 → Prop} {u v : ℕ}

def Tests (T : C → Set M) (good : C → (M → Word k) → Prop) (p : M ⊕ C → Word k)
    (φ : Coord k) (D : I → Set (M ⊕ C)) (r : I → M ⊕ C) (u v : ℕ) : Prop :=
  ∃ e : Fin v ↪ I, ∃ (W U : Fin u → Set (M ⊕ C)),
    Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
    (∀ i j, Disjoint (W i) (D (e j))) ∧
    (∀ i, ∀ x ∈ U i, ∃ j, r j = x ∧ D j ⊆ W i) ∧
    ∀ i, ∃ h, Valid good h ∧ ¬ Can T (W i) (U i) (scalar T h p φ)

/-- Divide the packing into paths to test, one spare per test, and one
untouched root per branch needed for a second application of packing. -/
theorem reserve (root : Rooted (net T h p 0) D r)
    (allow : Allowed T R w) (base : (net T h p 0).Sub ((fixed T w).shift σ))
    (real : Realizes T good φ R)
    (pack : Packed (net T h p 0) ((arms T R).shift σ) D r (u+(u+v))) :
    Tests T good p φ D r u v := by
  obtain ⟨F,π,snap,conn,S,odd,apart⟩ := pack
  have paths (i) : ∃ a ∈ F, ∃ b ∈ F, Signed.Path (((arms T R).shift σ).image π)
      (r a) (r b) 1 (S i) := by
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,path⟩ := odd i
    exact ⟨a,ha,b,hb,path⟩
  choose a ha b hb path using paths
  obtain ⟨e⟩ : Nonempty ((Fin u ⊕ Fin u ⊕ Fin v) ↪ Fin (u+(u+v))) :=
    Embedding.nonempty_of_card_le (by simp)
  let l := fun i ↦ e (.inl i)
  let s := fun i ↦ e (.inr (.inl i))
  let t := fun i ↦ e (.inr (.inr i))
  let P := fun i ↦ insert (r (a (s i))) (S (l i))
  have inc (i) : P i ⊆ S (s i) ∪ S (l i) :=
    Set.insert_subset (Or.inl (path _).left) Set.subset_union_right
  have inj : Injective (a ∘ t) := by
    intro i j eq
    by_contra ne
    exact (apart (show t i ≠ t j by simp [t,ne])).ne_of_mem (path _).left (path _).left
      (congrArg r eq)
  let W := fun i ↦ π ⁻¹' P i
  let U := fun i ↦ ({r (a (l i)),r (b (l i)),r (a (s i))} : Set (M ⊕ C))
  refine ⟨⟨_,inj⟩,W,U,?_,?_,?_,?_⟩
  · intro i j ne
    have d : Disjoint (S (s i) ∪ S (l i)) (S (s j) ∪ S (l j)) := by
      rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
      exact ⟨⟨apart (by simp [s,ne]),apart (by simp [l,s])⟩,
        apart (by simp [l,s]),apart (by simp [l,ne])⟩
    exact (d.mono (inc i) (inc j)).preimage π
  · intro i j
    have d : Disjoint (S (s i) ∪ S (l i)) (S (t j)) :=
      Set.disjoint_union_left.mpr ⟨apart (by simp [s,t]),apart (by simp [l,t])⟩
    apply Set.disjoint_left.mpr
    intro x hx hy
    have eq : π x = r (a (t j)) := snap.1 _ (ha _) _ hy
    exact Set.disjoint_left.mp d (inc i hx) (show π x ∈ S (t j) by rw [eq]; exact (path _).left)
  · intro i x hx
    have sub (j) (hj : j ∈ F) (mem : r j ∈ P i) : D j ⊆ W i :=
      fun y hy ↦ show π y ∈ P i by rw [snap.1 _ hj _ hy]; exact mem
    rcases hx with rfl|rfl|rfl
    · exact ⟨_,rfl,sub _ (ha _) (Set.mem_insert_of_mem _ (path _).left)⟩
    · exact ⟨_,rfl,sub _ (hb _) (Set.mem_insert_of_mem _ (path _).right)⟩
    exact ⟨_,rfl,sub _ (ha _) (Set.mem_insert _ _)⟩
  intro i
  have away : r (a (s i)) ∉ S (l i) :=
    Set.disjoint_left.mp (apart (show s i ≠ l i by simp [s,l])) (path _).left
  exact obstruct real p (probe root snap conn allow base (ha _) (hb _) (ha _) away (path _))

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
