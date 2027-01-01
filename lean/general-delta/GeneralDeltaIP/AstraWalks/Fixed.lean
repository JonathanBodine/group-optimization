import GeneralDeltaIP.AstraWalks.Split
import GeneralDeltaIP.AstraWalks.Projection

/-! # Self-mate and paired components -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths Relation
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X O R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I}


variable [Fintype V]

omit [Fintype V] in
theorem arc_reading (g : (f i).Goes x y) : ∃ b : Bool,
    (base f).tail (i,b) = x ∧ (base f).head (i,b) = y := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨true,rfl,rfl⟩
  exact ⟨false,rfl,rfl⟩

theorem list (h : Communicate f ∅ x y) :
    ∃ L, Follows (base f) x L y ∧ ∀ e ∈ L, edges f (orbit f x) e.1 := by
  obtain ⟨⟨_,r⟩,back⟩ := h
  induction r with
  | refl => exact ⟨[],rfl,by simp⟩
  | @tail v w r e ih =>
    have a := step e.1
    obtain ⟨L,walk,supp⟩ := ih (a.trans back)
    obtain ⟨⟨i,g⟩,_⟩ := e
    obtain ⟨b,t,d⟩ := arc_reading g
    refine ⟨L ++ [(i,b)],(follows_append _ _).mpr ⟨_,walk,t,d⟩,?_⟩
    intro j m
    rcases List.mem_append.mp m with k|k
    · exact supp _ k
    rw [List.mem_singleton.mp k]
    have through : Route f ∅ x v := ⟨notMem_empty _,r⟩
    refine ⟨of_arc g ⟨a,back.trans through⟩,?_⟩
    have s : v.1 ∈ orbit f x := mem_image_of_mem _ (in_block.mpr ⟨through,a.trans back⟩)
    have u : w.1 ∈ orbit f x := mem_image_of_mem _ (in_block.mpr ⟨through.trans a,back⟩)
    rcases Trails.tips g with h|h
    · exact h.1 ▸ s
    exact h.2 ▸ u

theorem negative (h : block f x = block f (mate x)) :
    ∃ C, Signs.OddCycle f C ∧ ∀ e ∈ C, edges f (orbit f x) e.1 := by
  obtain ⟨L,w,s⟩ := list (of_same h)
  obtain ⟨walk,parity⟩ := Signs.project w
  have neg : (L.map (Signs.physical f).gain).sum ≠ 0 := by
    rw [parity]
    simp only [mate]
    cases x.2 <;> decide
  obtain ⟨C,odd,sub⟩ := Signs.closed f _ _ walk neg
  exact ⟨C,odd,fun e m ↦ s e (sub m)⟩

private theorem count (q : ℕ) (h : packingBound f q) :
    ((orbits f).filter (fixed f)).card ≤ q := by
  let A := (orbits f).filter (fixed f)
  suffices Fintype.card A ≤ q by rwa [Fintype.card_coe] at this
  apply h (fun O : A ↦ O.val)
  · intro O R ne
    exact separated (mem_filter.mp O.property).1 (mem_filter.mp R.property).1
      (fun eq ↦ ne (Subtype.ext eq))
  intro O bal
  obtain ⟨m,x,e,hx⟩ := mem_filter.mp O.property
  obtain ⟨C,odd,s⟩ := negative hx
  apply bal
  exact ⟨C,odd,fun i hi ↦ ends m (e ▸ s i hi)⟩

theorem piece_sheet (p : block f x ≠ block f (mate x)) (C : SimpleCycle (base f))
    (support : ∀ e ∈ C.arcs, edges f (orbit f x) e.1) : Sheet C.verts := by
  have eq : orbit f x = orbit f C.start := by
    obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil _ C.nonempty
    exact (site_eq (y := (f e.1).tail) (support _ m).2).trans
      (site_eq (y := (f e.1).tail) (in_one C (arcInside C m).1)).symm
  intro y hy hm
  have mem : y.1 ∈ orbit f x := eq.symm ▸ in_one C (mem_image_of_mem _ hy)
  obtain ⟨z,hz,same⟩ := mem_image.mp mem
  have rel := cycleComm C hy hm
  apply of_different p z hz
  apply in_block.mpr
  apply (in_block.mp hz).trans
  rcases mate_cases same with rfl|rfl
  · exact rel
  exact mates rel

private theorem zero [AddCommGroup G] (p : block f x ≠ block f (mate x))
    (w : words f γ (edges f (orbit f x)) univ = {0}) :
    cycles f γ (edges f (orbit f x)) univ = ⊥ := by
  apply eq_bot_iff.mpr
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨C,_,s,rfl⟩
  obtain ⟨cyc,word,_⟩ := (Signs.projection.2 f (fun _ ↦ (0:ℤ))).2 C (piece_sheet p C s)
  have hit : total γ C.arcs ∈ words f γ (edges f (orbit f x)) univ := by
    refine ⟨_,?_,word.2,?_⟩
    · intro i hi
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact ⟨s e m,mem_univ _,mem_univ _⟩
    rw [List.sum_toFinset _ cyc.2.2.2,List.map_map]
    rfl
  rw [w] at hit
  exact hit

theorem orbitsLaw : OrbitsLaw := by
  intro V I G _ _ _ _ f γ
  refine ⟨⟨fun x ↦ ⟨reverse f x,own_site f x,mate_block f x⟩,fun _ h _ k ↦ separated h k,
    fun _ h _ ↦ ends h⟩,fun R ↦ ⟨splitWords f γ R,splitCycles f γ R⟩,
    fun _ _ ↦ refine_component,⟨fun _ h ↦ ⟨path (of_same h),negative h⟩,count⟩,?_⟩
  intro x p
  refine ⟨of_different p,?_,zero p⟩
  intro C sub
  exact ((Signs.projection.2 f γ).2 C (fun y hy hm ↦ of_different p y (sub hy) (sub hm))).2

end GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
