import GeneralDeltaChallenges.MarkRoom
import GeneralDeltaIP.MarkJoin.Basic

/-! # Choosing the sites and six labels for one room -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Rooms

open Matrix

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {A B R : Set V}
    {a : Fin 3 → V} {r : Fin 3 → ι} {cog : Bool} {X : Fin 3 → Set V}

def sites (X : Fin 3 → Set V) (U T : Set V) : Site → Set V :=
  Sum.elim X (fun o ↦ if o then U else T)

theorem edge (h : LinkSets G E A B) : ∃ i ∈ E, across G i A B := by
  obtain ⟨x,hx,y,hy,i,hi,m⟩ := h
  exact ⟨i,hi,x,hx,y,hy,m⟩

theorem outside (h : CliqueThree G E X ∨ ∃ U, U ⊆ R ∧ Joined G E U ∧
      (∀ j, Disjoint U (X j)) ∧ CenterThree G E X U) :
    ∃ (U : Set V) (f : Fin 3 → ι) (b : Bool),
      U ⊆ R ∧ Joined G E U ∧ (∀ j, Disjoint U (X j)) ∧
      (∀ j, f j ∈ E) ∧ ∀ T, Reads G f (sites X U T) b true := by
  rcases h with clique | ⟨U,sub,joined,apart,links⟩
  · obtain ⟨i,hi,ei⟩ := edge (clique 0 1 (by decide))
    obtain ⟨j,hj,ej⟩ := edge (clique 0 2 (by decide))
    obtain ⟨k,hk,ek⟩ := edge (clique 1 2 (by decide))
    refine ⟨∅,![i,j,k],false,Set.empty_subset _,Joined.empty _ _,fun _ ↦ by simp,?_,?_⟩
    · intro t
      fin_cases t
      · exact hi
      · exact hj
      exact hk
    exact fun _ ↦ ⟨ei,ej,ek⟩
  choose f mem acrossU using fun j ↦ edge (links j)
  exact ⟨U,f,true,sub,joined,apart,mem,fun _ ↦ acrossU⟩

theorem inside (form : Form G cog r a) (mem : ∀ j, a j ∈ X j) :
    ∃ T, Joined G Set.univ T ∧ (∀ u ∈ T, IsStar G r u a) ∧
      ∀ U, Reads G r (sites X U T) cog false := by
  cases cog
  · obtain ⟨_,p,q,t⟩ := (show IsCycle G r a from form)
    exact ⟨∅,Joined.empty _ _,fun _ h ↦ h.elim, fun _ ↦
      ⟨⟨_,mem 0,_,mem 1,p⟩,⟨_,mem 0,_,mem 2,q⟩,⟨_,mem 1,_,mem 2,t⟩⟩⟩
  obtain ⟨u,star⟩ := (show ∃ u, IsStar G r u a from form)
  refine ⟨{u},Joined.single _ _ _,?_,?_⟩
  · rintro _ rfl
    exact star
  exact fun _ j ↦ ⟨_,mem j,u,rfl,(star.2.2.1 j).symm⟩

theorem single (form : Form G cog r a) (config : Configuration G E R (fun j ↦ {a j}))
    (clear : ∀ u, IsStar G r u a → u ∉ R) :
    ∃ (S : Site → Set V) (f : Fin 3 → ι) (b : Bool),
      (∀ j, f j ∈ E) ∧ Reads G r S cog false ∧ Reads G f S b true ∧
      (∀ j, Joined G Set.univ (S j)) ∧ (∀ j k, j ≠ k → Disjoint (S j) (S k)) ∧
      ∀ j, ∀ u ∈ S j, u ∈ R ∨ IsStar G r u a := by
  obtain ⟨X,hX,hsep,hout⟩ := config
  obtain ⟨U,f,b,sub,joined,apart,hf,readF⟩ := outside hout
  obtain ⟨T,ht,star,readR⟩ := inside (X := X) form (fun j ↦ (hX j).1 rfl)
  have dis : Disjoint T R := Set.disjoint_left.mpr fun u hu ↦ clear u (star u hu)
  refine ⟨sites X U T,f,b,hf,readR U,readF T,?_,?_,?_⟩
  · rintro (j|(_|_))
    · exact (hX j).2.2.mono (Set.subset_univ _)
    · exact ht
    exact joined.mono (Set.subset_univ _)
  · rintro (j|(_|_)) (k|(_|_)) ne
    · exact hsep j k (fun eq ↦ ne (congrArg Sum.inl eq))
    · exact (dis.mono_right (hX j).2.1).symm
    · exact (apart j).symm
    · exact dis.mono_right (hX k).2.1
    · exact (ne rfl).elim
    · exact dis.mono_right sub
    · exact apart k
    · exact (dis.mono_right sub).symm
    exact (ne rfl).elim
  rintro (j|(_|_)) u hu
  · exact .inl ((hX j).2.1 hu)
  · exact .inr (star u hu)
  exact .inl (sub hu)

end GroupOptimization.GeneralDeltaIP.Mark.Rooms
