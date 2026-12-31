import GeneralDeltaChallenges.MarkInside
import GeneralDeltaIP.MarkPool.Basic

/-! # The edge shore induced by the reachable interior of a piece -/

namespace GroupOptimization.GeneralDeltaIP.Mark.LocalTest

open Selection

variable {ι V : Type} {G : Ends ι V} {cog : Bool} {r : Fin 3 → ι} {t : Fin 3 → V}
  {Y L : Set ι} {X A : Set V}

def shore (G : Ends ι V) (Y L : Set ι) (r : Fin 3 → ι) (A : Set V) : Set ι :=
  Set.range r ∪ {i | i ∈ interior L r ∧ ∃ v ∈ A \ border G Y, Incident G i v}

/-- A star center has no incident edge outside the mark. -/
theorem corner (form : Form G cog r t) : border G (Set.range r) ⊆ Set.range t := by
  rintro w ⟨⟨_,⟨j,rfl⟩,hw⟩,i,hi,inc⟩
  unfold Form at form
  split at form
  · obtain ⟨u,_,_,meet,only⟩ := form
    rcases incident_pair (meet j) hw with rfl | eq
    · exact (hi (only i inc)).elim
    exact ⟨j,eq.symm⟩
  obtain ⟨_,p,q,r'⟩ := form
  have mem {v z} (h : w = t v ∨ w = t z) : w ∈ Set.range t :=
    h.elim (fun e ↦ ⟨v,e.symm⟩) (fun e ↦ ⟨z,e.symm⟩)
  fin_cases j
  · exact mem (incident_pair p hw)
  · exact mem (incident_pair q hw)
  exact mem (incident_pair r' hw)

theorem pair {u v : V} {i : ι} (p : Incident G i u) (q : Incident G i v) :
    v = u ∨ Meets G i u v := by
  unfold Incident at p q
  unfold Meets
  grind

theorem limited (form : Form G cog r t) (sub : Set.range r ⊆ L) (dis : Disjoint Y L)
    (start : Set.range t \ X ⊆ A) (stop : Disjoint A (exits G Y L))
    (closed : ∀ u ∈ A \ border G Y, ∀ v, Near G (interior L r) u v → v ∉ ∅ ∪ X → v ∈ A) :
    border G (shore G Y L r A) ⊆ X ∪ (A ∩ border G Y) := by
  rintro v ⟨⟨i,hi,touch⟩,j,hj,other⟩
  by_cases hx : v ∈ X
  · exact .inl hx
  have inA : v ∈ A := by
    rcases hi with mark | ⟨inside,u,hu,inc⟩
    · exact start ⟨corner form ⟨⟨i,mark,touch⟩,j,fun h ↦ hj (.inl h),other⟩,hx⟩
    rcases pair inc touch with rfl|meet
    · exact hu.1
    exact closed u hu v ⟨i,inside,meet⟩ (by simpa using hx)
  have inL : i ∈ L := hi.elim (fun h ↦ sub h) (fun h ↦ h.1.1)
  refine .inr ⟨inA,?_⟩
  by_contra out
  have off : j ∉ Y ∪ L := by
    rintro (hy|hl)
    · exact out ⟨⟨j,hy,other⟩,i,fun h ↦ Set.disjoint_left.mp dis h inL,touch⟩
    exact hj (.inr ⟨⟨hl,fun h ↦ hj (.inl h)⟩,v,⟨inA,out⟩,other⟩)
  exact Set.disjoint_left.mp stop inA ⟨⟨⟨i,.inr inL,touch⟩,j,off,other⟩,out⟩

theorem combined {S : Set ι} (h : border G S ⊆ X ∪ (A ∩ border G Y)) :
    border G (Y ∪ S) ⊆ border G Y ∪ X := by
  rintro v ⟨⟨i,hi,touch⟩,j,hj,other⟩
  rcases hi with y|s
  · exact .inl ⟨⟨i,y,touch⟩,j,fun z ↦ hj (.inl z),other⟩
  exact (h ⟨⟨i,s,touch⟩,j,fun z ↦ hj (.inr z),other⟩).elim Or.inr (fun z ↦ .inl z.2)

end GroupOptimization.GeneralDeltaIP.Mark.LocalTest
