import GeneralDeltaIP.AstraWalks.Support

/-! # Decomposing words and cycle subgroups after arbitrary vertex deletions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths Relation
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X O R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I}


open private Trails.split_zero from GeneralDeltaIP.AstraWalks.Width

variable [Fintype V]

def place (f : I → Dart V) (i : I) := orbit f (f i).tail

private theorem inside_place (z : ∑ i ∈ S, Values f i = 0) (m : i ∈ S) :
    Signs.Inside f (place f i) i :=
  ends (member _ _) ⟨supported z _ m,own_site _ _⟩

private theorem separate (z : ∑ i ∈ S, Values f i = 0) (O : Finset V) :
    ∑ i ∈ S.filter (fun i ↦ place f i = O), Values f i = 0 := by
  refine (Trails.split_zero (filter_subset _ _) z ?_).1
  refine disjoint_left.mpr fun v hv kv ↦ ?_
  obtain ⟨i,m,hi⟩ := mem_biUnion.mp hv
  obtain ⟨j,n,hj⟩ := mem_biUnion.mp kv
  obtain ⟨mi,eq⟩ := mem_filter.mp m
  obtain ⟨mj,no⟩ := mem_sdiff.mp n
  have ne : place f i ≠ place f j :=
    fun same ↦ no (mem_filter.mpr ⟨mj,same.symm.trans eq⟩)
  have hit {e : I} (me : e ∈ S) (h : v ∈ ({(f e).tail.1,(f e).head.1} : Finset V)) : v ∈ place f e := by
    obtain ⟨a,b⟩ := inside_place z me
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact a
    exact b
  exact disjoint_left.mp (separated (member _ _) (member _ _) ne) (hit mi hi) (hit mj hj)

variable [AddCommGroup G]

private theorem recombine (w : Finset V → G) (ok : ∀ O ∈ orbits f, w O ∈ words f γ (edges f O) R)
    (A : Finset (Finset V)) (sub : A ⊆ orbits f) :
    Equality.Realized f γ (R ∩ A.biUnion id) (∑ O ∈ A, w O) := by
  induction A using Finset.induction_on with
  | empty => rw [sum_empty]; exact Equality.Realized.zero
  | @insert O A no ih =>
    obtain ⟨m,s⟩ := insert_subset_iff.mp sub
    obtain ⟨B,b,z,val⟩ := ok O m
    have here : Equality.Realized f γ (R ∩ O) (w O) := by
      refine ⟨B,z,val,?_⟩
      intro i hi
      obtain ⟨e,x,y⟩ := b i hi
      have a := ends m e
      exact ⟨mem_inter.mpr ⟨x,a.1⟩,mem_inter.mpr ⟨y,a.2⟩⟩
    rw [sum_insert no,biUnion_insert]
    refine here.add (ih s) ?_ (inter_subset_inter Subset.rfl subset_union_left)
      (inter_subset_inter Subset.rfl subset_union_right)
    refine disjoint_left.mpr fun v p q ↦ ?_
    obtain ⟨U,hU,k⟩ := mem_biUnion.mp (mem_inter.mp q).2
    exact disjoint_left.mp (separated m (s hU) (fun e ↦ no (e.symm ▸ hU))) (mem_inter.mp p).2 k

theorem splitWords (f : I → Dart V) (γ : I → G) (R : Finset V) :
    words f γ (fun _ ↦ True) R =
      {g | ∃ w : Finset V → G, (∀ O ∈ orbits f, w O ∈ words f γ (edges f O) R) ∧
        ∑ O ∈ orbits f, w O = g} := by
  ext g
  constructor
  · rintro ⟨S,ok,z,rfl⟩
    have maps : ∀ i ∈ S, place f i ∈ orbits f := fun _ _ ↦ member _ _
    refine ⟨fun O ↦ ∑ i ∈ S.filter (fun i ↦ place f i = O), γ i,?_,sum_fiberwise_of_maps_to maps γ⟩
    intro O _
    refine ⟨_,?_,separate z O,rfl⟩
    intro i m
    obtain ⟨hi,rfl⟩ := mem_filter.mp m
    exact ⟨⟨supported z _ hi,own_site _ _⟩,(ok _ hi).2⟩
  rintro ⟨w,h,rfl⟩
  obtain ⟨S,z,s,inside⟩ := (recombine w h _ Subset.rfl).mono inter_subset_left
  exact ⟨S,fun i hi ↦ ⟨trivial,inside i hi⟩,z,s⟩

open PackingTransversals WallAccess

theorem in_one (C : SimpleCycle (base f)) : sites C.verts ⊆ orbit f C.start :=
  sites_mono (fun _ hy ↦ in_block.mpr (cycleComm C (cycle_start_mem C) hy))

theorem splitCycles (f : I → Dart V) (γ : I → G) (R : Finset V) :
    cycles f γ (fun _ ↦ True) R = ⨆ O ∈ orbits f, cycles f γ (edges f O) R := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨C,sub,_,rfl⟩
    have incl : cycles f γ (edges f (orbit f C.start)) R ≤
        ⨆ O ∈ orbits f, cycles f γ (edges f O) R := by
          exact le_iSup_of_le _ (le_iSup_of_le (member f C.start) le_rfl)
    apply incl
    exact AddSubgroup.subset_closure ⟨C,sub,
      fun _ m ↦ ⟨arcInternal C m,in_one C (arcInside C m).1⟩,rfl⟩
  refine iSup₂_le fun O _ ↦ AddSubgroup.closure_mono ?_
  rintro _ ⟨C,sub,_,rfl⟩
  exact ⟨C,sub,fun _ _ ↦ trivial,rfl⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
