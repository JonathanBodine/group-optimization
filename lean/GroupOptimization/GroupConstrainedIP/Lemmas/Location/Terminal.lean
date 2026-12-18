import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Contraction

/-!
# Reachability cuts for singleton strong components
-/

noncomputable section

namespace GroupOptimization.GroupConstrainedIP.Location

open RootedWall DirectedPaths Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : _root_.Digraph V} {I X : Finset V}

open scoped Classical

private theorem finalVertex (T : Finset V) (ne : T.Nonempty) (free : ∀ x ∈ T, x ∉ X)
    (anti : ∀ x ∈ T, ∀ y ∈ T, WalkAvoiding D x y X → WalkAvoiding D y x X → x = y) :
    ∃ x ∈ T, ∀ y ∈ T, WalkAvoiding D x y X → x = y := by
  let S := fun x ↦ T.filter fun y ↦ WalkAvoiding D x y X
  obtain ⟨x,hx,hm⟩ := T.exists_min_image (fun x ↦ (S x).card) ne
  refine ⟨x,hx,fun y hy hxy ↦ anti x hx y hy hxy ?_⟩
  have eq : S y = S x := by
    apply eq_of_subset_of_card_le _ (hm y hy)
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,through hxy h⟩
  have he : x ∈ S y := eq.symm ▸ (show x ∈ S x from mem_filter.mpr ⟨hx,refl (free _ hx)⟩)
  exact (mem_filter.mp he).2

private theorem terminal (T : Finset V) (free : ∀ x ∈ T, x ∉ X)
    (anti : ∀ x ∈ T, ∀ y ∈ T, WalkAvoiding D x y X → WalkAvoiding D y x X → x = y)
    (k : ℕ) (hk : k ≤ T.card) :
    ∃ U ⊆ T, U.card = k ∧ ∀ x ∈ U, ∀ y ∈ T, WalkAvoiding D x y X → y ∈ U := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨U,hu,he,closed⟩ := ih (by omega)
    have ht : (T \ U).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset hu,he]; omega
    obtain ⟨x,hx,last⟩ := finalVertex (T \ U) ht (fun x h ↦ free x (mem_sdiff.mp h).1)
      (fun x h y h' ↦ anti x (mem_sdiff.mp h).1 y (mem_sdiff.mp h').1)
    obtain ⟨hx,hnu⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hnu,he],?_⟩
    intro z hz y hy path
    rcases mem_insert.mp hz with rfl|hz
    · by_cases h : y ∈ U
      · exact mem_insert_of_mem h
      · exact mem_insert.mpr (.inl (last y (mem_sdiff.mpr ⟨hy,h⟩) path).symm)
    · exact mem_insert_of_mem (closed _ hz _ hy path)

def Closed (D : _root_.Digraph V) (X Z : Finset V) : Prop :=
  (∀ x ∈ Z, x ∉ X) ∧ ∀ x ∈ Z, ∀ y, WalkAvoiding D x y X → y ∈ Z

theorem cutOfSingletons (small : 3*(X.card+1) ≤ I.card)
    (single : ∀ x ∈ I, ∀ C, IsSCCAfter D X C → x ∈ C → C.card < 2) :
    ∃ Z, Closed D X Z ∧ (I ∩ Z).card = X.card+1 := by
  have anti : ∀ x ∈ I \ X, ∀ y ∈ I \ X,
      WalkAvoiding D x y X → WalkAvoiding D y x X → x = y := by
    intro x hx y _ a b
    by_contra hne
    obtain ⟨C,hc,hs,hm⟩ := nonsingleton a b hne
    exact (single x (mem_sdiff.mp hx).1 C hc hm).not_ge hs
  have hl : X.card + 1 ≤ (I \ X).card := by
    have : I.card - X.card ≤ (I \ X).card := le_card_sdiff ..
    omega
  obtain ⟨U,hu,he,closed⟩ := terminal (I \ X) (fun _ hx ↦ (mem_sdiff.mp hx).2)
    anti _ hl
  let Z := univ.filter fun y ↦ ∃ x ∈ U, WalkAvoiding D x y X
  have free : ∀ y ∈ Z, y ∉ X := by
    intro y hy
    obtain ⟨_,x,_,W,_,rfl,hw⟩ := mem_filter.mp hy
    exact hw _ (List.getLast_mem _)
  have eq : I ∩ Z = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨hi,hz⟩ := mem_inter.mp hy
      obtain ⟨_,x,hx,h⟩ := mem_filter.mp hz
      exact closed x hx y (mem_sdiff.mpr ⟨hi,free y hz⟩) h
    · intro hy
      obtain ⟨hi,hx⟩ := mem_sdiff.mp (hu hy)
      exact mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,y,hy,refl hx⟩⟩
  refine ⟨Z,⟨free,?_⟩,eq ▸ he⟩
  intro x hx y path
  obtain ⟨_,z,hz,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,z,hz,through h path⟩

end GroupOptimization.GroupConstrainedIP.Location
