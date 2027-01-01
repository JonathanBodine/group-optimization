import GeneralDeltaIP.AstraWalks.Fixed

/-! # Lifting a switching potential with constant mate sum in each orbit -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths Relation
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X O R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I}


variable [AddCommGroup G] {H : AddSubgroup G} {h : State V → G}

omit [AddCommGroup G] in
private theorem erase {L : List (I × Bool)} (w : Follows (gainLift f γ) x L y) :
    Follows (base f) x L y := by
  induction L generalizing x with
  | nil => exact w
  | cons e L ih => exact ⟨w.1,ih w.2⟩

omit [AddCommGroup G] in
private theorem reaches (γ : I → G) (r : Route f ∅ x y) :
    ReflTransGen (gainLift f γ).digraph.Adj x y := by
  obtain ⟨_,r⟩ := r
  induction r with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨⟨i,g⟩,_⟩ := e
    obtain ⟨b,t,d⟩ := arc_reading g
    exact ih.tail ⟨(i,b),t,d⟩

def Fits (f : I → Dart V) (γ : I → G) (H : AddSubgroup G) (h : State V → G) :=
  ∀ i, internal f i → ∀ x y, (f i).Goes x y → γ i + h x - h y ∈ H

theorem initial (f : I → Dart V) (γ : I → G) (R : Finset V) (full : ∀ x, x ∈ R) :
    ∃ h, Fits f γ (cycles f γ (fun _ ↦ True) R) h := by
  obtain ⟨h,ok⟩ := (switchingLaw (D := gainLift f γ)).2 (cycles f γ (fun _ ↦ True) R)
    (fun C ↦ AddSubgroup.subset_closure
      ⟨⟨⟨C.start,C.finish,C.arcs,erase C.follows⟩,C.closed,C.nonempty,C.nodupVerts⟩,
      fun _ _ ↦ full _,fun _ _ ↦ trivial,rfl⟩)
  refine ⟨h,?_⟩
  intro i m x y g
  have k := arc_of g m
  obtain ⟨b,t,d⟩ := arc_reading g
  have e : (gainLift f γ).tail (i,b) ∈ scc (gainLift f γ).digraph ((gainLift f γ).head (i,b)) := by
    change (base f).tail (i,b) ∈ scc _ ((base f).head (i,b))
    rw [t,d]
    exact ⟨reaches γ k.2,reaches γ k.1⟩
  have j := ok (i,b) e
  change γ i + h ((base f).tail (i,b)) - h ((base f).head (i,b)) ∈ _ at j
  rwa [t,d] at j

def pair (h : State V → G) (x : State V) := h x + h (mate x)

theorem pair_mate (h : State V → G) (x : State V) : pair h (mate x) = pair h x := by
  simp [pair,mate_twice,add_comm]

theorem Fits.diff (a : Fits f γ H h) (c : Communicate f ∅ x y) :
    pair h x - pair h y ∈ H := by
  obtain ⟨⟨_,r⟩,back⟩ := c
  induction r with
  | refl => simp
  | @tail v w r e ih =>
    have b := step e.1
    obtain ⟨⟨i,g⟩,_⟩ := e
    have m := of_arc g ⟨b,back.trans ⟨notMem_empty _,r⟩⟩
    have t := H.sub_mem (a i m v w g) (a i m _ _ (Trails.backwards g))
    convert H.add_mem (ih (b.trans back)) t using 1
    unfold pair
    abel

variable [Fintype V]

theorem Fits.lift (a : Fits f γ H h) :
    ∃ k, Fits f γ H k ∧ ∀ x y, Communicate f ∅ x y → pair k x = pair k y := by
  have ex (O : Finset V) : ∃ c, ∀ x, orbit f x = O → c - pair h x ∈ H := by
    by_cases e : ∃ z, orbit f z = O
    · obtain ⟨z,rfl⟩ := e
      refine ⟨pair h z,?_⟩
      intro x eq
      have m : x.1 ∈ orbit f z := eq ▸ own_site f x
      obtain ⟨y,hy,s⟩ := mem_image.mp m
      have good := a.diff (in_block.mp hy)
      rcases mate_cases s with rfl|rfl
      · exact good
      rwa [pair_mate] at good
    exact ⟨0,fun x eq ↦ (e ⟨x,eq⟩).elim⟩
  choose c spec using ex
  let k := fun x : State V ↦ if x.2 then h x else c (orbit f x) - h (mate x)
  have shift (x : State V) : k x - h x ∈ H := by
    unfold k
    split
    · simp
    convert spec _ x rfl using 1
    unfold pair
    abel
  have const (x : State V) : pair k x = c (orbit f x) := by
    unfold pair k
    rw [reverse,mate_twice]
    cases x with
    | mk v b => cases b <;> simp [mate]
  refine ⟨k,?_,?_⟩
  · intro i m x y g
    convert H.add_mem (a i m x y g) (H.sub_mem (shift x) (shift y)) using 1
    abel
  intro x y p
  rw [const,const,orbit,orbit,same p]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Orbits
