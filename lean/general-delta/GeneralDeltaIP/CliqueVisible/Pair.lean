import GeneralDeltaChallenges.CliqueVisible
import GeneralDeltaIP.CliquePrimary.Results
import GeneralDeltaIP.CliqueThroughSlots.Basic

/-! # A folded elementary word with two visible contacts is an old-cell traversal -/

namespace GroupOptimization.GeneralDeltaIP.Clique.VisibleComponents

open Relations Function

variable {E M : Type} {k l : ℕ} {A U W : Space E} {Q : Set E} {tag t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i j : E} {x : Bits E} {u v : M}

theorem project (split : Independent A tag) (j : E) (hx : x ∈ A) :
    (tag ⁻¹' {j}).indicator x ∈ privateSpace A tag j :=
  Pair.mem_onSet.mpr ⟨split {j} x hx,Set.support_indicator_subset ..⟩

variable [Fintype E] [Fintype M]

/-- Any two distinct nonzero entries already specify the trace of a private word. -/
theorem trace (disp : SplitDisplay U Q l tag A W f g) (hx : x ∈ privateSpace A tag j)
    (ne : u ≠ v) (hu : f x u ≠ 0) (hv : f x v ≠ 0) : f x = pair u v := by
  have hit : (boundary A tag f j).Nonempty := ⟨u,_,⟨x,hx,rfl⟩,hu⟩
  obtain ⟨comp,small,even⟩ := disp.local_data j (boundary_fiber hit)
  obtain ⟨a,_,b,_,ab,eq⟩ := (contactPairs A _ comp f even small).2.1 x hx
    (fun zero ↦ hu (congrFun zero u))
  have sub : {u,v} ⊆ support (f x) := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  apply bits_equal
  rw [support_pair ne]
  exact (Set.eq_of_subset_of_ncard_le sub
    (by rw [eq,support_pair ab,Set.ncard_pair ab,Set.ncard_pair ne])).symm

theorem traversal (disp : SplitDisplay U Q l tag A W f g)
    (focus : Focused (boundary A tag f) tag t R)
    (through : NoThroughGain A tag f g R Y)
    (elem : Pair.Elementary (privateSpace (fold A f (R ∪ Y)ᶜ) t i) x)
    (hu : u ∈ R) (hv : v ∈ R) (ne : u ≠ v) (nu : f x u ≠ 0) (nv : f x v ≠ 0) :
    f x = pair u v ∧ g x = 0 := by
  let X := fold A f (R ∪ Y)ᶜ
  have many : (sees X t f R i).Nontrivial :=
    ⟨u,⟨⟨_,⟨x,elem.1,rfl⟩,nu⟩,hu⟩,v,⟨⟨_,⟨x,elem.1,rfl⟩,nv⟩,hv⟩,ne⟩
  obtain ⟨j,_,_,same⟩ := findPrimary A X tag t f R inf_le_left disp.cells.1 focus i many
  let y := (tag ⁻¹' {j}).indicator x
  have hy : y ∈ privateSpace A tag j := project disp.cells.1 j elem.1.1.1
  have eq : f y = pair u v := trace disp hy ne
    (fun h ↦ nu ((same x elem.1 u hu).trans h)) (fun h ↦ nv ((same x elem.1 v hv).trans h))
  have dis : Disjoint R (R ∪ Y)ᶜ := Set.disjoint_left.mpr fun _ hr out ↦ out (.inl hr)
  have keep : y ∈ privateSpace X tag j := ThroughSlots.keep hy eq dis hu hv
  have whole : Pair.Elementary X x := Pair.elementary_of_onSet (S := t ⁻¹' {i}) elem
  have sub : support y ⊆ support x := by
    intro e he
    have inside := (Pair.mem_onSet.mp hy).2 he
    exact fun zero ↦ he ((Set.indicator_of_mem inside x).trans zero)
  have nz : y ≠ 0 := fun zero ↦ ScalarChoices.nonzero ne (by rw [← eq,zero,map_zero])
  have iden : x = y := bits_equal (Set.Subset.antisymm (whole.2.2 _ keep.1 nz sub) sub)
  have old : Pair.Elementary (privateSpace X tag j) x :=
    ⟨iden.symm ▸ keep,whole.2.1,fun z hz ↦ whole.2.2 z hz.1⟩
  have read := (congrArg f iden).trans eq
  exact ⟨read,through j u hu v hv ne x old read⟩

end GroupOptimization.GeneralDeltaIP.Clique.VisibleComponents
