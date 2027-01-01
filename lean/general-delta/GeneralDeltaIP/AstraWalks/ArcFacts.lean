import GeneralDeltaChallenges.AstraWalksPorts
import GeneralDeltaIP.CriticalLift.Sites

/-! # Arcs, reversal, object deletion and isolation -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

theorem dual : (walkGraph f p).Adj a b ↔ (walkGraph f p).Adj (flip b) (flip a) := by
  cases a <;> cases b <;> simp [Signs.flip,walkGraph,mate_twice]

theorem revChain (h : W.IsChain (walkGraph f p).Adj) :
    (reverse W).IsChain (walkGraph f p).Adj := by
  rw [reverse,List.isChain_map,List.isChain_reverse]
  exact h.imp fun _ _ m ↦ dual.mp m

theorem revRoute (h : route f p i j W) : route f p j i (reverse W) := by
  obtain ⟨l,r,c⟩ := h
  refine ⟨?_,?_,revChain c⟩
  · simp [reverse,r]; rfl
  simp [reverse,l]; rfl

theorem back (h : ReflTransGen (walkGraph f p).Adj a b) :
    ReflTransGen (walkGraph f p).Adj (flip b) (flip a) := by
  induction h with
  | refl => exact .refl
  | tail _ m ih => exact .head (dual.mp m) ih

theorem deletes {X : Finset V} (h : spot f p x = some s) (m : s.1 ∈ X) :
    through f p X x.1 := by
  rcases x with ⟨e|j,b⟩ <;> cases b <;> simp [spot] at h <;> subst s
  · exact Or.inr m
  · exact Or.inl m
  exact m

set_option maxHeartbeats 600000 in
theorem arcFacts : ArcFacts := by
  intro V I P f p
  refine ⟨?_,?_,?_,?_,fun _ _ ↦ dual,fun _ ↦ revChain,?_,?_⟩
  · intro x s h a
    cases a with
    | inl => simp [walkGraph]
    | inr u =>
      change spot f p x = some (mate u) ↔ _
      rw [h,Option.some.injEq,Sum.inr.injEq]
      exact ⟨fun e ↦ by rw [e,mate_twice],fun e ↦ by rw [e,mate_twice]⟩
  · intro x a
    cases a <;> simp [walkGraph]
  · intro i a
    cases a <;> simp [walkGraph,leaf,source,spot,mate]
  · intro a b
    cases a <;> cases b <;> simp [walkGraph]
  · intro O a b
    cases a <;> cases b <;> simp [erase,walkGraph,kept] <;> exact and_comm
  intro X s h a
  cases a with
  | inr => simp [erase]
  | inl x =>
    exact ⟨fun ⟨n,e⟩ ↦ n (deletes (s := mate s) e h),
      fun ⟨n,e⟩ ↦ n (deletes (x := mate x) e h)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
