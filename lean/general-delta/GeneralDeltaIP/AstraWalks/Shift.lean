import GeneralDeltaIP.AstraWalks.Potentials

/-! # Moving all retained labels into the original cycle subgroup -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths Relation
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X O R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I}


variable [Fintype V] [AddCommGroup G] {h : State V → G}

omit [Fintype V] in
theorem wordEquality (p : Adjust f γ δ h) (R : Finset V) :
    words f δ (internal f) R = words f γ (fun _ ↦ True) R := by
  ext g
  constructor
  · rintro ⟨S,ok,z,rfl⟩
    exact ⟨S,fun i m ↦ ⟨trivial,(ok i m).2⟩,z,(wordAdjust p z).2.symm⟩
  rintro ⟨S,ok,z,rfl⟩
  obtain ⟨good,val⟩ := wordAdjust p z
  exact ⟨S,fun i m ↦ ⟨good i m,(ok i m).2⟩,z,val⟩

theorem cycleEquality (p : Adjust f γ δ h) (R : Finset V) :
    cycles f δ (internal f) R = cycles f γ (fun _ ↦ True) R := by
  unfold cycles
  congr 1
  ext g
  constructor
  · rintro ⟨C,sub,_,rfl⟩
    exact ⟨C,sub,fun _ _ ↦ trivial,(cycleAdjust p C).symm⟩
  rintro ⟨C,sub,_,rfl⟩
  exact ⟨C,sub,fun _ m ↦ arcInternal C m,cycleAdjust p C⟩

theorem shift : Shift := by
  intro V I G _ _ _ _ f γ H
  obtain ⟨h,fit⟩ := initial f γ univ mem_univ
  obtain ⟨k,ok,pairs⟩ := fit.lift
  let δ : I → H := fun i ↦ if m : internal f i then
    ⟨γ i + k (f i).tail - k (f i).head,ok i m _ _ (.inl ⟨rfl,rfl⟩)⟩ else 0
  have p : Adjust f γ (fun i ↦ (δ i : G)) k := by
    intro i m x y g
    simp only [δ,dite_eq_left m]
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    have const := pairs _ _ m
    unfold pair at const
    calc
      _ = γ i + (k (f i).tail + k (mate (f i).tail)) - k (f i).head -
          k (mate (f i).tail) := by abel
      _ = _ := by rw [const]; abel
  refine ⟨δ,?_,fun R ↦ ⟨wordEquality p R,cycleEquality p R⟩⟩
  intro i
  exact ⟨fun m ↦ ⟨_,member _ (f i).tail,m,own_site _ _⟩,fun ⟨_,_,e⟩ ↦ e.1⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
