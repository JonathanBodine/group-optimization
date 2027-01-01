import GeneralDeltaIP.AstraWalks.Orbits
import GeneralDeltaIP.AstraWalks.Width

/-! # Every binary word uses only internal arcs -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths Relation
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X O R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I}


open Trails
open private Trails.split_zero from GeneralDeltaIP.AstraWalks.Width

theorem forward (s : Segment f S x y) : Route f ∅ x y := by
  induction s with
  | empty => exact (refl _ _).1
  | cons a _ _ ih => exact (step ⟨_,a⟩).trans ih

variable [AddCommGroup G] {h : State V → G}

def Adjust (f : I → Dart V) (γ δ : I → G) (h : State V → G) :=
  ∀ i, internal f i → ∀ x y, (f i).Goes x y → δ i = γ i + h x - h y

theorem telescope (p : Adjust f γ δ h) (s : Segment f S x y) (r : Route f ∅ y x) :
    (∀ i ∈ S, internal f i) ∧ ∑ i ∈ S, δ i = (∑ i ∈ S, γ i) + h x - h y := by
  induction s with
  | empty => simp
  | @cons B x z y i g fresh t ih =>
    have a := step (f := f) ⟨i,g⟩
    have b := of_arc g ⟨a,(forward t).trans r⟩
    obtain ⟨k,l⟩ := ih (r.trans a)
    refine ⟨?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact b
      exact k _ hj
    rw [sum_insert fresh,sum_insert fresh,p i b x z g,l]
    abel

theorem wordAdjust (p : Adjust f γ δ h) (z : ∑ i ∈ S, Values f i = 0) :
    (∀ i ∈ S, internal f i) ∧ ∑ i ∈ S, δ i = ∑ i ∈ S, γ i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · simp [e]
    by_cases c : Connected f S
    · obtain ⟨x,t⟩ := longest c ⟨e,z⟩
      simpa using telescope p t (refl _ _).1
    unfold Connected at c
    push Not at c
    obtain ⟨B,m,n,k,d⟩ := c
    obtain ⟨x,y⟩ := Trails.split_zero m z d
    obtain ⟨a,b⟩ := ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨m,k⟩) x
    obtain ⟨r,t⟩ := ih _ (sdiff_ssubset m n) y
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases v : i ∈ B
      · exact a _ v
      exact r _ (mem_sdiff.mpr ⟨hi,v⟩)
    rw [← sum_sdiff m,t,b,sum_sdiff m]

theorem cycleAdjust [Fintype V] (p : Adjust f γ δ h) (C : SimpleCycle (base f)) :
    total δ C.arcs = total γ C.arcs := by
  suffices ∀ L : List (I × Bool), ∀ x y, Follows (base f) x L y → L ⊆ C.arcs →
      total δ L = total γ L + h x - h y by
    simpa [C.closed] using this C.arcs _ _ C.follows (List.Subset.refl _)
  intro L
  induction L with
  | nil =>
    intro x y h _
    obtain rfl : x = y := h
    simp [total]
  | cons e L ih =>
    intro x y walk sub
    obtain ⟨rfl,w⟩ := walk
    have a := p e.1 (arcInternal C (sub (by simp))) _ _
      (Equality.reading f (fun _ ↦ (0:ℤ)) e)
    have b := ih _ _ w (fun _ m ↦ sub (List.mem_cons_of_mem _ m))
    change δ e.1 + total δ L = γ e.1 + total γ L + _ - _
    rw [b,a]
    unfold base
    abel

omit [AddCommGroup G] in
theorem supported (z : ∑ i ∈ S, Values f i = 0) : ∀ i ∈ S, internal f i :=
  (wordAdjust (γ := fun _ ↦ (0:ℤ)) (δ := fun _ ↦ 0) (h := fun _ ↦ 0)
    (fun _ _ _ _ _ ↦ by simp) z).1

end GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
