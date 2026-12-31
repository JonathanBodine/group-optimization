import GeneralDeltaChallenges.RouteReserve
import GeneralDeltaIP.SignedMatched.Branch
import GeneralDeltaIP.SignedTwins.Results

/-! # Reserving an adjacent branch for each marked root -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed Function
open scoped Classical

namespace Shifting

variable {V I K : Type} {G : Net V} {L : I → Set V} {i j : I} {u : V}

theorem join (model : Full G L) (ne : i ≠ j) : Connected G (L i ∪ L j) := by
  obtain ⟨_,edge⟩ := model.2.2.2 i j ne
  exact (model.2.2.1 i).join (model.2.2.1 j) edge

/-- Keep the entire spare branch, together with the tail of a simple
path to it. Leaving out the first vertex frees the marked root. -/
theorem tail (model : Full G L) (ne : i ≠ j) (hu : u ∈ L i) :
    ∃ D, L j ⊆ D ∧ D ⊆ L i ∪ L j ∧ Connected G D ∧
      u ∉ D ∧ ∃ v ∈ D, v ∈ near G u := by
  obtain ⟨y,hy⟩ := model.1 j
  have off : u ∉ L j := Set.disjoint_left.mp (model.2.1 ne) hu
  obtain ⟨_,_,sub,path⟩ := join model ne u (.inl hu) y (.inr hy)
  unfold Signed.Path at path
  generalize (0 : ℕ) = d at path
  cases path with
  | nil => exact (off hy).elim
  | @step _ v _ a _ S _ adj away rest =>
    exact ⟨S ∪ L j,Set.subset_union_right,
      Set.union_subset (Set.insert_subset_iff.mp sub).2 Set.subset_union_right,
      rest.path.connected.union (model.2.2.1 j) ⟨_,rest.right,hy⟩,
      fun hit ↦ hit.elim away off,v,.inl rest.left,a,adj⟩

def goal (G : Net V) (S : Set V) (q : K → V) {t : ℕ} : S ⊕ K ⊕ Fin t → Set V → Prop
  | .inl s, D => s.val ∈ D
  | .inr (.inl k), D => q k ∉ D ∧ ∃ v ∈ D, v ∈ near G (q k)
  | .inr (.inr _), _ => True

end Shifting

theorem shiftRoots : ShiftRoots := by
  intro V K _ _ G S q t inj apart routed
  let n := S.ncard + Fintype.card K + t
  let J := S ⊕ K ⊕ Fin t
  let I := ↥(S ∪ Set.range q) ⊕ Fin n
  obtain ⟨L,model,root⟩ := routed
  obtain ⟨b⟩ : Nonempty (J ↪ Fin n) := by
    apply Embedding.nonempty_of_card_le
    have count : Fintype.card S = S.ncard := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    simp [J,n,Fintype.card_sum,count,add_assoc]
  let extra : J → I := fun i ↦ .inr (b i)
  let old : J → I := fun i ↦ match i with
    | .inl s => .inl ⟨s.val,.inl s.property⟩
    | .inr (.inl k) => .inl ⟨q k,.inr (Set.mem_range_self k)⟩
    | .inr (.inr _) => extra i
  have einj : Injective extra := fun _ _ h ↦ b.injective (Sum.inr.inj h)
  have cross (i j) (ne : i ≠ j) : old i ≠ extra j := by
    rcases i with s|k|l
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
    exact einj.ne ne
  have oinj : Injective old := by
    rintro (s|k|l) (u|m|r) eq
    · have e : s.val = u.val :=
        congrArg (fun z : ↥(S ∪ Set.range q) ↦ z.val) (Sum.inl.inj eq)
      exact congrArg Sum.inl (Subtype.ext e)
    · have e : s.val = q m := congrArg Subtype.val (Sum.inl.inj eq)
      exact (Set.disjoint_left.mp apart s.property ⟨m,e.symm⟩).elim
    · exact (Sum.inl_ne_inr eq).elim
    · have e : q k = u.val := congrArg Subtype.val (Sum.inl.inj eq)
      exact (Set.disjoint_left.mp apart u.property ⟨k,e⟩).elim
    · exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (inj (congrArg Subtype.val (Sum.inl.inj eq)))
    · exact (Sum.inl_ne_inr eq).elim
    · exact (Sum.inl_ne_inr eq.symm).elim
    · exact (Sum.inl_ne_inr eq.symm).elim
    exact einj eq
  let group := fun i ↦ L (old i) ∪ L (extra i)
  have separate : Pairwise (fun i j ↦ Disjoint (group i) (group j)) := by
    intro i j ne
    exact Disjoint.sup_left
      (Disjoint.sup_right (model.2.1 (oinj.ne ne)) (model.2.1 (cross i j ne)))
      (Disjoint.sup_right (model.2.1 (cross j i ne.symm).symm) (model.2.1 (einj.ne ne)))
  have pick (i : J) : ∃ D, L (extra i) ⊆ D ∧ D ⊆ group i ∧ Connected G D ∧
      Shifting.goal G S q i D := by
    rcases i with s|k|l
    · exact ⟨_,Set.subset_union_right,Set.Subset.rfl,
        Shifting.join model Sum.inl_ne_inr,.inl (root ⟨s.val,.inl s.property⟩)⟩
    · exact Shifting.tail model Sum.inl_ne_inr (root ⟨q k,.inr (Set.mem_range_self k)⟩)
    exact ⟨_,Set.Subset.rfl,Set.subset_union_right,model.2.2.1 _,trivial⟩
  choose D contains sub conn goal using pick
  refine ⟨D,⟨fun i ↦ (model.1 _).mono (contains i),
    fun i j ne ↦ (separate ne).mono (sub i) (sub j),conn,?_⟩,?_,
    fun s ↦ goal (.inl s),fun k ↦ (goal (.inr (.inl k))).2⟩
  · intro i j ne
    obtain ⟨a,x,hx,y,hy,edge⟩ := model.2.2.2 _ _ (einj.ne ne)
    exact ⟨a,x,contains i hx,y,contains j hy,edge⟩
  intro i
  apply Set.disjoint_left.mpr
  rintro _ h ⟨k,rfl⟩
  by_cases eq : i = .inr (.inl k)
  · subst i
    exact (goal (.inr (.inl k))).1 h
  exact Set.disjoint_left.mp (separate eq) (sub i h)
    (.inl (root ⟨q k,.inr (Set.mem_range_self k)⟩))

end GroupOptimization.GeneralDeltaIP.Routing
