import GeneralDeltaIP.SignedClear.Cost

/-! # Shortening a member of an odd packing -/

namespace GroupOptimization.GeneralDeltaIP.Signed.ClearBranches

variable {V I : Type}

/-- A member of a packing with endpoint indices and cost recorded. -/
structure Member (G : Net V) (B : I → Set V) (r : I → V) where
  a : I
  b : I
  vertices : Set V
  cost : ℕ
  path : Trip G (toll B) (r a) (r b) 1 vertices cost

variable {G : Net V} {B : I → Set V} {r : I → V} {k : ℕ}

def Separate (P : Fin k → Member G B r) :=
  Pairwise (fun i j ↦ Disjoint (P i).vertices (P j).vertices)

theorem Separate.update {P : Fin k → Member G B r} (h : Separate P)
    (i : Fin k) (m : Member G B r)
    (clear : ∀ j, i ≠ j → Disjoint m.vertices (P j).vertices) :
    Separate (Function.update P i m) := by
  intro u v ne
  by_cases ui : u = i
  · subst u
    rw [Function.update_self, Function.update_of_ne ne.symm]
    exact clear v ne
  by_cases vi : v = i
  · subst v
    rw [Function.update_self, Function.update_of_ne ui]
    exact (clear u (Ne.symm ui)).symm
  rw [Function.update_of_ne ui, Function.update_of_ne vi]
  exact h ne

/-- Both pieces of a trip meeting an unused branch cost at least one.
Joining the odd piece to a free path from that branch reduces the cost. -/
theorem shorten (model : Model G B) (root : ∀ j, r j ∈ B j)
    (m : Member G B r) {j : I} (na : m.a ≠ j) (nb : m.b ≠ j)
    {z : V} {A : Set V} (hit : z ∈ m.vertices) (hz : z ∈ B j)
    (path : Trip G (toll B) (r j) z 0 A 0) (meet : A ∩ m.vertices ⊆ {z}) :
    ∃ n : Member G B r, n.cost < m.cost ∧ n.vertices ⊆ A ∪ m.vertices := by
  obtain ⟨a,b,L,R,l,t,f,g,un,_,parity,total⟩ := m.path.split hit
  have posL := positive model na f (root _) hz
  have posR := positive model nb.symm g hz (root _)
  have ls : L ⊆ m.vertices := Set.subset_union_left.trans un.subset
  have rs : R ⊆ m.vertices := Set.subset_union_right.trans un.subset
  by_cases ha : a = 1
  · have p := path.merge (f.reverse (symmetric B)) (fun _ h ↦ meet ⟨h.1,ls h.2⟩)
    rw [zero_add,zero_add,ha] at p
    exact ⟨⟨j,m.a,_,_,p⟩,show l < m.cost by omega,Set.union_subset_union_right _ ls⟩
  · have hb : b = 1 := by
      have zero : a = 0 := (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) a ha
      simpa [zero] using parity
    have p := path.merge g (fun _ h ↦ meet ⟨h.1,rs h.2⟩)
    rw [zero_add,zero_add,hb] at p
    exact ⟨⟨j,m.b,_,_,p⟩,show t < m.cost by omega,Set.union_subset_union_right _ rs⟩

theorem improve (model : Model G B) (root : ∀ j, r j ∈ B j)
    {P : Fin k → Member G B r} (h : Separate P) {j : I}
    (na : ∀ i, (P i).a ≠ j) (nb : ∀ i, (P i).b ≠ j)
    {x : V} (hx : x ∈ B j) (used : x ∈ ⋃ i, (P i).vertices) :
    ∃ Q : Fin k → Member G B r, Separate Q ∧ (∑ i, (Q i).cost) < ∑ i, (P i).cost := by
  obtain ⟨_,_,sub,p⟩ := model.tree j _ (root _) _ hx
  obtain ⟨z,hz,A,sa,path,meet⟩ := first p sub used
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨n,cheap,inside⟩ := shorten model root (P i) (na i) (nb i) hi
    (sub (sa path.right)) path (fun _ h ↦ meet ⟨h.1,Set.mem_iUnion.mpr ⟨i,h.2⟩⟩)
  refine ⟨Function.update P i n, h.update i n ?_, ?_⟩
  · intro u ne
    have sep := Set.disjoint_left.mp (h ne)
    refine Set.disjoint_left.mpr ?_
    intro v hv hu
    rcases inside hv with mem | mem
    · have eq : v = z := meet ⟨mem,Set.mem_iUnion.mpr ⟨u,hu⟩⟩
      exact sep hi (eq ▸ hu)
    · exact sep mem hu
  · refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,by simpa using cheap⟩
    intro u _
    by_cases eq : u = i
    · subst u
      simpa using cheap.le
    rw [Function.update_of_ne eq]

end GroupOptimization.GeneralDeltaIP.Signed.ClearBranches
