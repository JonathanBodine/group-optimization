import GeneralDeltaChallenges.AstraWalksDifference
import GeneralDeltaIP.FlowEquality.Access
import GeneralDeltaIP.AstraWalks.OddSigns

/-! # The nodes accessible from one side of a cut -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable [Fintype I] [Fintype P] {d : Bool}

def startAt (I : Type) (side : P → Bool) (d : Bool) :=
  univ.image (fun i : Side side d ↦ (source i.val : Node I P))

def ban (f : I → Dart V) (p : P → State V) (X : Finset V) :=
  univ.filter fun x : Node I P ↦ through f p X x.1

def head (f : I → Dart V) (p : P → State V) (side : P → Bool) (d : Bool) (X : Finset V) :=
  Access (steps f p) (startAt I side d) (ban f p X)

def separated (f : I → Dart V) (p : P → State V) (side : P → Bool) (d : Bool) (X : Finset V) :=
  ∀ i, side i = d → ¬ head f p side d X (leaf i)

def dropSet (f : I → Dart V) (p : P → State V) (side : P → Bool) (d : Bool) (X : Finset V) :=
  univ.filter fun u ↦ ¬ ∃ x, x.1 = u ∧ head f p side d X x

theorem safe_of (h : head f p side d X x) : ¬ through f p X x.1 :=
  fun a ↦ Access.out h (mem_filter.mpr ⟨mem_univ _,a⟩)

theorem taken (h : head f p side d X x) : x.1 ∉ dropSet f p side d X :=
  fun a ↦ (mem_filter.mp a).2 ⟨x,rfl,h⟩

theorem allowed (h : x.1 ∉ dropSet f p side d X) :
    head f p side d X x ∨ head f p side d X (mate x) := by
  have a : ∃ y, y.1 = x.1 ∧ head f p side d X y :=
    Classical.byContradiction fun n ↦ h (mem_filter.mpr ⟨mem_univ _,n⟩)
  obtain ⟨y,m,u⟩ := a
  rcases mate_cases m with rfl|rfl
  · exact .inl u
  exact .inr u

omit [Fintype I] [Fintype P] in
theorem step_back (e : (steps f p).Adj x y) : (steps f p).Adj (mate y) (mate x) := by
  obtain ⟨s,m,n⟩ := e
  exact ⟨mate s,by rwa [mate_twice],by rwa [mate_twice]⟩

theorem only_head (h : separated f p side d X)
    (a : head f p side d X x) (b : head f p side d X (mate x)) : False := by
  induction a with
  | start m _ =>
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact h _ i.property b
  | step a e _ ih =>
    exact ih (.step b (step_back e) (fun k ↦ safe_of a (mem_filter.mp k).2))

theorem source_side (a : head f p side d X (source i)) : side i = d := by
  cases a with
  | start m _ =>
    obtain ⟨j,_,u⟩ := mem_image.mp m
    obtain rfl : j.val = i := by simpa [source] using u
    exact j.property
  | step _ e _ =>
    obtain ⟨s,_,u⟩ := e
    simp [mate,source,spot] at u

theorem side_source (a : side i = d) (m : ¬ through f p X (.inr i)) :
    head f p side d X (source i) :=
  .start (mem_image.mpr ⟨⟨i,a⟩,mem_univ _,rfl⟩)
    (fun t ↦ m (mem_filter.mp t).2)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports