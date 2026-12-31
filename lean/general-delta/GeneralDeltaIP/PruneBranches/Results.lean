import GeneralDeltaChallenges.PrunePattern
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Separating three copies of a minor by pinning the first branch -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Function Binary Relations Block

private theorem project_minor {E M : Type} {U : Space E} {V : Space M}
    {W P : Set E} {f : M → E} (pin : P ⊆ W) (label : Set.range f ⊆ W)
    (inj : Injective f) (off : ∀ i, f i ∉ P)
    (read : ∀ x ∈ U, (∀ e ∈ P, x e = 0) → x ∘ f ∈ V)
    (write : ∀ z ∈ V, ∃ x ∈ U, (∀ e ∈ P, x e = 0) ∧ x ∘ f = z) :
    HasMinor (project U W) V := by
  let g : M → W := fun j ↦ ⟨f j,label (Set.mem_range_self _)⟩
  refine (Grid.readMinor _ _).mpr ⟨Subtype.val ⁻¹' P,g,
    fun _ _ eq ↦ inj (congrArg Subtype.val eq),off,?_⟩
  ext z
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩
    exact read x hx (fun e he ↦ zero ⟨e,pin he⟩ he)
  intro hz
  obtain ⟨x,hx,zero,rfl⟩ := write z hz
  exact ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,fun i hi ↦ zero i hi,rfl⟩

theorem branches : Branches := by
  intro E M _ _ U V minor
  obtain ⟨P,f,inj,off,eq⟩ := (Grid.readMinor _ _).mp minor
  let q (i : Fin 3) (j : M) := f (i,j)
  let W := P ∪ Set.range (q 0)
  have mono (i) : Injective (q i) := fun _ _ e ↦ (Prod.mk.inj (inj e)).2
  have dis (i) (hi : i ≠ 0) : Disjoint W (Set.range (q i)) := by
    apply Set.disjoint_right.mpr
    rintro _ ⟨j,rfl⟩ (hp|⟨k,same⟩)
    · exact off _ hp
    exact hi (Prod.mk.inj (inj same)).1.symm
  have read (x) (hx : x ∈ U) (zero : ∀ e ∈ P, x e = 0) (i) : x ∘ q i ∈ V := by
    have mem : x ∘ f ∈ triples V := eq ▸ Grid.mem_pinRead.mpr ⟨x,hx,zero,rfl⟩
    exact mem i
  have write (i) (z) (hz : z ∈ V) :
      ∃ x ∈ U, (∀ e ∈ P, x e = 0) ∧ x ∘ q i = z ∧ ∀ j, j ≠ i → x ∘ q j = 0 := by
    let y : Bits (Fin 3 × M) := fun a ↦ if a.1 = i then z a.2 else 0
    have mem : y ∈ triples V := by
      intro j
      by_cases same : j = i
      · simpa [y,same] using hz
      simp only [y,ite_eq_right same]
      exact V.zero_mem
    rw [← eq] at mem
    obtain ⟨x,hx,zero,same⟩ := Grid.mem_pinRead.mp mem
    refine ⟨x,hx,zero,funext fun k ↦ ?_,fun j ne ↦ funext fun k ↦ ?_⟩
    · exact (congrFun same (i,k)).trans (ite_eq_left rfl)
    exact (congrFun same (j,k)).trans (ite_eq_right ne)
  have free (i) (hi : i ≠ 0) (z) (hz : z ∈ V) :
      ∃ x ∈ center U W, x ∘ q i = z ∧ ∀ j, j ≠ i → x ∘ q j = 0 := by
    obtain ⟨x,hx,zero,val,other⟩ := write i z hz
    refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,val,other⟩
    rintro e (hp|⟨k,rfl⟩)
    · exact zero e hp
    exact congrFun (other 0 hi.symm) k
  have restrict (x) (hx : x ∈ center U W) (i) : x ∘ q i ∈ V :=
    read x hx.1 (fun e he ↦ (Wing.mem_center_iff.mp hx).2 e (.inl he)) i
  have branch (i) (hi : i ≠ 0) : HasMinor (project (center U W) (Set.range (q i))) V := by
    apply project_minor (P := ∅) (Set.empty_subset _) Set.Subset.rfl (mono i)
      (fun _ ↦ Set.notMem_empty _) (fun x hx _ ↦ restrict x hx i)
    intro z hz
    obtain ⟨x,hx,val,_⟩ := free i hi z hz
    exact ⟨x,hx,by simp,val⟩
  refine ⟨W,_,_,dis 1 (by decide),dis 2 (by decide),?_,branch 1 (by decide),
    branch 2 (by decide),?_⟩
  · apply project_minor Set.subset_union_left Set.subset_union_right (mono 0)
      (fun j ↦ off (0,j)) (fun x hx zero ↦ read x hx zero 0)
    intro z hz
    obtain ⟨x,hx,zero,val,_⟩ := write 0 z hz
    exact ⟨x,hx,zero,val⟩
  intro y hy
  obtain ⟨x,hx,val,other⟩ := free 2 (by decide) _ (restrict y hy 2)
  refine ⟨x,hx,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact congrFun (other 1 (by decide)) k
  rintro _ ⟨k,rfl⟩
  exact congrFun val k

end GroupOptimization.GeneralDeltaIP.Prune
