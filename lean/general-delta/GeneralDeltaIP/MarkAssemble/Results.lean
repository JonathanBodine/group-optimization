import GeneralDeltaIP.MarkAssemble.Stage

/-! # Combining the three interval patterns into disjoint rooms

Each room uses the two neighboring marks for links and keeps its middle
mark untouched. The order of the arms is undone on the three final sites.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Assembling
open scoped Classical

namespace Assembling

theorem restore {ι V : Type} {G : Ends ι V} {E : Set ι} {R : Set V}
    {A : Fin 3 → Set V} {b : Fin 3 → V} (p : Equiv.Perm (Fin 3))
    (touch : ∀ j, b (p j) ∈ A j) (config : Configuration G E R A) :
    Configuration G E R (fun j ↦ {b j}) := by
  obtain ⟨X,sites,apart,form⟩ := config
  refine ⟨X ∘ p.symm,fun j ↦ ⟨Set.singleton_subset_iff.mpr ?_,(sites _).2⟩,
    fun j k ne ↦ apart _ _ (p.symm.injective.ne ne),?_⟩
  · apply (sites _).1
    simpa using touch (p.symm j)
  rcases form with clique | ⟨U,sub,joined,dis,center⟩
  · exact .inl fun j k ne ↦ clique _ _ (p.symm.injective.ne ne)
  exact .inr ⟨U,sub,joined,fun _ ↦ dis _,fun _ ↦ center _⟩

end Assembling

theorem assemble : TripodStep → ParallelStep → FlankedStep → MakeRooms := by
  intro tripod parallel flanked ι C V _ _ _ s d m n G cog e a q π l W K f r Z net fan zones
  refine ⟨room G e a q l K r Z,?_,fan.small,fun _ _ ne ↦ share net fan zones ne,?_,?_⟩
  · intro i j eq
    exact congrArg Prod.fst (zones.inj (a₁ := (i,1)) (a₂ := (j,1)) (fan.inj eq))
  · intro i u star j
    apply exclude net fan star
    intro k ne eq
    exact ne (congrArg Prod.snd (zones.inj (a₁ := (j,k)) (a₂ := (i,1)) eq.symm))
  intro i
  apply restore (A := K (r i 1)) (π (r i 1)) (fan.corner (r i 1))
  have st := stage net fan zones i
  rcases zones.plan i with h|h|h
  · exact tripod _ _ _ _ _ _ _ _ _ _ st h
  · exact parallel _ _ _ _ _ _ _ _ _ _ st h
  exact flanked _ _ _ _ _ _ _ _ _ _ st h

end GroupOptimization.GeneralDeltaIP.Mark
