import GroupOptimization.DeltaModularIP.Shared.TableCut.TableAvailable

/-! # Disjoint pieces between minimum cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Binary Relations

variable {E : Type} [Fintype E] {U : Space E} {A B D F : Set E} {m : ℕ}

private theorem uncrossBands (con : Grid.Connects U A B m)
    (d : D ∈ optimum U A B m) (f : F ∈ optimum U A B m) :
    D ∪ F ∈ optimum U A B m ∧ D ∩ F ∈ optimum U A B m := by
  have left : A ⊆ D ∪ F := d.1.trans Set.subset_union_left
  have right : A ⊆ D ∩ F := Set.subset_inter d.1 f.1
  have lo : Disjoint (D ∪ F) B := Set.disjoint_union_left.mpr ⟨d.2.1,f.2.1⟩
  have hi : Disjoint (D ∩ F) B := d.2.1.mono_left Set.inter_subset_left
  have h := cutOrder_submodular U D F
  rw [d.2.2,f.2.2] at h
  have := con _ left lo
  have := con _ right hi
  exact ⟨⟨left,lo,by omega⟩,⟨right,hi,by omega⟩⟩

private theorem combine (con : Grid.Connects U A B m) (d : D ∈ optimum U A B m)
    (C : Set (Set E)) (sub : C ⊆ optimum U A B m) : D ∪ ⋃₀ C ∈ optimum U A B m := by
  induction C, Set.toFinite C using Set.Finite.induction_on with
  | empty => simpa using d
  | @insert X C _ _ ih =>
    rw [Set.sUnion_insert,Set.union_left_comm]
    exact (uncrossBands con (sub (Set.mem_insert _ _)) (ih ((Set.subset_insert _ _).trans sub))).1

theorem disjointBands :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Mark Block in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (A B : Set E)
      (m : ℕ) (s : I → Set E), Bands U A B m s →
        ∃ L D R, Pieces U m s L D R ∧ A ⊆ L ∧ Disjoint D B := by
  rintro E I _ _ U A B m s ⟨con,⟨L₀,base,off⟩,single⟩
  choose C opt inside away using single
  let empty := {X ∈ optimum U A B m | ∀ i, Disjoint X (s i)}
  let L := L₀ ∪ ⋃₀ empty
  have low : L ∈ optimum U A B m := combine con base empty (fun _ h ↦ h.1)
  have miss (i) : Disjoint L (s i) := by
    refine Set.disjoint_union_left.mpr ⟨off i,Set.disjoint_left.mpr ?_⟩
    intro x hx hs
    obtain ⟨X,hX,hx⟩ := Set.mem_sUnion.mp hx
    exact Set.disjoint_left.mp (hX.2 i) hx hs
  have overlap (i j) (ne : i ≠ j) : C i ∩ C j ⊆ L := by
    have mem : C i ∩ C j ∈ empty := by
      refine ⟨(uncrossBands con (opt i) (opt j)).2,fun k ↦ ?_⟩
      by_cases eq : i = k
      · subst k
        exact (away j i ne.symm).mono_left Set.inter_subset_right
      exact (away i k eq).mono_left Set.inter_subset_left
    exact fun _ h ↦ .inr (Set.mem_sUnion.mpr ⟨_,mem,h⟩)
  let D := L ∪ ⋃₀ Set.range C
  let R (i) := C i \ L
  have high : D ∈ optimum U A B m :=
    combine con low _ (Set.range_subset_iff.mpr opt)
  refine ⟨L,D,R,⟨Set.subset_union_left,low.2.2,high.2.2,?_,?_,?_,?_⟩,low.1,high.2.1⟩
  · exact fun i j ne ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hi.2 (overlap i j ne ⟨hi.1,hj.1⟩)
  · exact fun i _ h ↦ ⟨inside i h,fun hx ↦ Set.disjoint_left.mp (miss i) hx h⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨.inr (Set.mem_sUnion.mpr ⟨_,Set.mem_range_self i,hi.1⟩),hi.2⟩
    rintro ⟨hx,no⟩
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.mem_sUnion.mp (hx.resolve_left no)
    exact Set.mem_iUnion.mpr ⟨i,hi,no⟩
  intro i
  constructor
  · have eq : L ∪ R i = L ∪ C i := by ext; simp [R]
    rw [eq]
    exact (uncrossBands con low (opt i)).1.2.2
  let others := C '' ({i}ᶜ : Set I)
  have eq : D \ R i = L ∪ ⋃₀ others := by
    ext x
    constructor
    · rintro ⟨hx,no⟩
      by_cases hl : x ∈ L
      · exact .inl hl
      obtain ⟨_,⟨j,rfl⟩,hj⟩ := Set.mem_sUnion.mp (hx.resolve_left hl)
      have ne : j ≠ i := fun h ↦ no ⟨h ▸ hj,hl⟩
      exact .inr (Set.mem_sUnion.mpr ⟨_,⟨j,ne,rfl⟩,hj⟩)
    rintro (hl|hx)
    · exact ⟨.inl hl,fun h ↦ h.2 hl⟩
    obtain ⟨_,⟨j,ne,rfl⟩,hj⟩ := Set.mem_sUnion.mp hx
    exact ⟨.inr (Set.mem_sUnion.mpr ⟨_,Set.mem_range_self j,hj⟩),
      fun h ↦ h.2 (overlap j i ne ⟨hj,h.1⟩)⟩
  rw [eq]
  exact (combine con low others (by rintro _ ⟨j,_,rfl⟩; exact opt j)).2.2

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Splitting all prescribed blocks at twice the order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

theorem split :
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E)
      (P S T R : Set E) (m : ℕ) (s : I → Set E),
      Family U P S T R m s →
        ∃ W, distance (keep U (pool P S T R s)) W ≤ 2*m ∧ Separated W R s := by
  intro E I _ _ U P S T R m s h
  let W := keep U (pool P S T R s)
  obtain ⟨A,D,J,parts,_,dis⟩ := disjointBands W S (T ∪ R) m s
    (available _ _ _ _ _ _ _ h)
  have le := middleDistance W A D parts.base
  rw [parts.order,parts.top,← two_mul] at le
  refine ⟨_,le,groupTags _ _ s J parts.covers ?_ parts.apart (middleClosed W m s A D J parts)⟩
  intro i
  have sub : J i ⊆ D \ A := parts.all ▸ Set.subset_iUnion J i
  exact dis.mono (sub.trans Set.sdiff_subset) Set.subset_union_right

end GroupOptimization.DeltaModularIP.Shared.TableCut

end
